import VerifiedTalmud.Catalog
/-! 9:8:3. The flags mark his absence and her oath. He limits the case to a document on which interest keeps growing. -/
namespace Talmud.CollectingInHisAbsence
open Catalog

def words : List String := ["וְהַנִּפְרַעַת", "שֶׁלֹּא", "בְּפָנָיו", "לֹא", "תִפָּרַע", "אֶלָּא", "בִשְׁבוּעָה.", "וְנִפְרָעִין", "מֵאָדָם", "שֶׁלֹּא", "בְפָנָיו.", "אָמַר", "רִבִּי", "יִרְמְיָה.", "תִּיפְתָּר", "בִּשְׁטָר", "שֶׁהָרִיבִּית", "אוֹכֶלֶת", "בּוֹ.", "וּבֵית", "דִּין", "גּוֹבִין", "רִבִּית.", "תִּיפְתָּר", "שֶׁעָרַב", "לוֹ", "מִן", "הַגּוֹי."]

abbrev paid (absent oath : Bool) := !absent || oath
abbrev collected (absent interestAccruing : Bool) := !absent || interestAccruing

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 11).take 3 = ["אָמַר", "רִבִּי", "יִרְמְיָה."]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 3).take 4 = ["לֹא", "תִפָּרַע", "אֶלָּא", "בִשְׁבוּעָה."]) ∧
    (paid true o = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 14).take 5 = ["תִּיפְתָּר", "בִּשְׁטָר", "שֶׁהָרִיבִּית", "אוֹכֶלֶת", "בּוֹ."]) ∧
    (collected true i = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.CollectingInHisAbsence
