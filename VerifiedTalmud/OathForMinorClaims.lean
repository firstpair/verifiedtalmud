import VerifiedTalmud.Catalog
/-! 7:7:5. The first flag marks a debt on which interest is accruing. The second marks the case in which he stood surety toward a gentile. Each case is offered as a separate resolution. -/
namespace Talmud.OathForMinorClaims
open Catalog

def words : List String := ["הָכָא", "אַתָּ", "מַר.", "אֵין", "נִשְׁבָּעִין", "עַל", "טַעֲנַת", "חֶרֶשׁ", "שׁוֹטֶה", "וְקָטָן.", "וְהָכָא", "אַתָּ", "מַר.", "אֲבָל", "נִשְׁבָּעִין", "לַקָּטָן", "וְלַהֶקְדֵּשׁ.", "בְּנִפְרָעִין", "מִנִּיכְסֵי", "קָטָן.", "וְנִפְרָעִין", "מֵאָדָם", "שֶׁלֹּא", "בְפָנָיו.", "אָמַר", "רִבִּי", "יִרְמְיָה.", "תִּיפְתָּר", "בְּשֶׁרִבִּית", "אוֹכֶלֶת", "בּוֹ.", "וּבֵית", "דִּין", "גּוֹבִין", "רִבִּית.", "תִּיפְתָּר", "בְּעָרַב", "לוֹ", "מִגּוֹי."]

abbrev collected (interest guaranteed : Bool) := interest || guaranteed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 26).take 1 = ["יִרְמְיָה."]) else
  false

theorem textualCase (i g : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 27).take 4 = ["תִּיפְתָּר", "בְּשֶׁרִבִּית", "אוֹכֶלֶת", "בּוֹ."] ∧
     (words.drop 35).take 4 = ["תִּיפְתָּר", "בְּעָרַב", "לוֹ", "מִגּוֹי."]) ∧
    (collected i g = false ↔ i = false ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases g <;> decide

theorem consequence (i g : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 17).take 3 = ["בְּנִפְרָעִין", "מִנִּיכְסֵי", "קָטָן."]) ∧
    (collected true g = true ∧ collected i true = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases g <;> decide

end Talmud.OathForMinorClaims
