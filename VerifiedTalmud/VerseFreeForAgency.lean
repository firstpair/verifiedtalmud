import VerifiedTalmud.Catalog
/-! 41b:15. The Gemara says the derivation works for Rabbi Yehoshua ben Korḥa. Rabbi Yonatan uses the verse for another teaching, so the Gemara seeks a different source for him. -/
namespace Talmud.VerseFreeForAgency
open Catalog

def words : List String := ["הניחא", "לרבי", "יהושע", "בן", "קרחה", "אלא", "לרבי", "יונתן", "דמפיק", "ליה", "להאי", "קרא", "לדרשא", "אחרינא", "מנא", "לן", "דתניא", "רבי", "יונתן", "אומר", "מנין", "שכל", "ישראל", "כולן", "יוצאים"]

abbrev verseAvailable (p : Person) : Bool := decide (p = «rabbi-yehoshua-b-korha»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-korha» then decide ((words.drop 2).take 3 = ["יהושע", "בן", "קרחה"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 7).take 1 = ["יונתן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-korha» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 0).take 5 = ["הניחא", "לרבי", "יהושע", "בן", "קרחה"]) ∧
    (verseAvailable «rabbi-yehoshua-b-korha» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-korha» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 5).take 11 = ["אלא", "לרבי", "יונתן", "דמפיק", "ליה", "להאי", "קרא", "לדרשא", "אחרינא", "מנא", "לן"]) ∧
    (verseAvailable «rabbi-yonatan» = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VerseFreeForAgency
