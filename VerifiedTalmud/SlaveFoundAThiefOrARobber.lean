import VerifiedTalmud.Catalog
/-! 7:3:2. Rebbi Ḥiyya teaches that a slave found to be a thief or a gambler has been received: the buyer has no claim. Plain “Rebbi Ḥiyya” teaching a baraita is taken to be the Tanna Rabbi Ḥiyya. A robber or one proscribed by the government has not been received, and the sale can be undone. The flag marks a thief or gambler as well. -/
namespace Talmud.SlaveFoundAThiefOrARobber
open Catalog

def words : List String := ["הלכה:", "וּמָהוּ", "מַחֲזִיר", "לוֹ.", "מָעוֹת", "כול׳.", "תַּנֵּי", "רִבִּי", "חִיָיה.", "הַמּוֹכֵר", "עֶבֶד", "לַחֲבֵירוֹ", "וְנִמְצָא", "גַּנָּב", "אוֹ", "קוּבְיָסְטוֹס", "הִגִּיעוֹ.", "נִמְצָא", "לֵיסְטֵיס", "אוֹ", "מוּכְתָּב", "לַמַּלְכוּת", "לֹא", "הִגִּיעוֹ."]

abbrev accepted (thiefOrGambler robberOrProscribed : Bool) : Bool := !robberOrProscribed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 6).take 3 = ["תַּנֵּי", "רִבִּי", "חִיָיה."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 12).take 5 = ["וְנִמְצָא", "גַּנָּב", "אוֹ", "קוּבְיָסְטוֹס", "הִגִּיעוֹ."]) ∧
    (accepted true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 17).take 7 = ["נִמְצָא", "לֵיסְטֵיס", "אוֹ", "מוּכְתָּב", "לַמַּלְכוּת", "לֹא", "הִגִּיעוֹ."]) ∧
    (accepted t true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.SlaveFoundAThiefOrARobber
