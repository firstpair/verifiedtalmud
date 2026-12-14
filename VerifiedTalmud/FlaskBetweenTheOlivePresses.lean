import VerifiedTalmud.Catalog
/-! 1:4:9. The first flag records that the flask is full; the second that it stands where the work is finished. Rabbi Mana asks whether its place, where processing is not yet complete, prevents the obligation. Placed where the work is not complete, the flask would not yet be subject to tithes even though it is full. -/
namespace Talmud.FlaskBetweenTheOlivePresses
open Catalog

def words : List String := ["רִבִּי", "מָנָא", "בָּעֵי", "הָיְתָה", "צְלוֹחִית", "מְלֵיאָה", "וּנְתוּנָה", "בֵּין", "פַּצִּים", "לַחֲבֵירוֹ", "נִטְבְּלָה", "אוֹ", "מֵאַחַר", "שֶׁהִיא", "נְתוּנָה", "בְמָקוֹם", "שֶׁלֹּא", "נִגְמְרָה", "מְלַאכְתּוֹ", "לֹא", "נִטְבְּלָה."]

abbrev tevel (fullFlask placeFinished : Bool) := fullFlask && placeFinished

def inPassage (p : Person) : Bool :=
  if p = «rabbi-mana-(ii)» then decide ((words.drop 0).take 3 = ["רִבִּי", "מָנָא", "בָּעֵי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-mana-(ii)» = true ∧
     (words.drop 3).take 7 = ["הָיְתָה", "צְלוֹחִית", "מְלֵיאָה", "וּנְתוּנָה", "בֵּין", "פַּצִּים", "לַחֲבֵירוֹ"]) ∧
    (tevel true w = w ∧ tevel false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-mana-(ii)» = true ∧
     (words.drop 12).take 7 = ["מֵאַחַר", "שֶׁהִיא", "נְתוּנָה", "בְמָקוֹם", "שֶׁלֹּא", "נִגְמְרָה", "מְלַאכְתּוֹ"]) ∧
    (tevel f false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FlaskBetweenTheOlivePresses
