import VerifiedTalmud.Catalog
/-! 38b:6. The narrative places the misconduct of the flood and dispersion generations together as grounds for the renewed question. The two fields record that the objection was made and that the answer affirms continuing forbearance toward humanity. -/
namespace Talmud.TheAngelsRenewTheirObjection
open Catalog

def words : List String := ["כיון", "שהגיע", "לאנשי", "דור", "המבול", "ואנשי", "דור", "הפלגה", "שמעשיהן", "מקולקלין", "אמרו", "לפניו", "רבש\"ע", "לא", "יפה", "אמרו", "ראשונים", "לפניך", "אמר", "להן", "(ישעיהו", "מו,", "ד)", "ועד", "זקנה", "אני", "הוא", "ועד", "שיבה", "אני", "אסבול", "וגו'"]

abbrev occasions458 := ["flood","dispersion"]
abbrev reply458 (objection : Bool) := (objection,true)

def inPassage (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 20).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase  :
    (inPassage «isaiah» = true ∧
     (words.drop 2).take 8 = ["לאנשי", "דור", "המבול", "ואנשי", "דור", "הפלגה", "שמעשיהן", "מקולקלין"] ∧
     (words.drop 13).take 5 = ["לא", "יפה", "אמרו", "ראשונים", "לפניך"]) ∧
    (occasions458.length = 2 ∧ occasions458[0]? ≠ occasions458[1]?) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «isaiah» = true ∧
     (words.drop 23).take 8 = ["ועד", "זקנה", "אני", "הוא", "ועד", "שיבה", "אני", "אסבול"]) ∧
    (reply458 true = (true,true)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheAngelsRenewTheirObjection
