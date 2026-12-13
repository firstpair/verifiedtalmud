import VerifiedTalmud.Catalog
/-! 79a:9. Rabbi Yoḥanan reports Rabbi Shimon ben Yehotzadak’s account of the passersby. Their first inference compares royal and ordinary subjects. Their second compares the protection of strangers and Israel. With both starting points granted, both conclusions follow. In this reconstruction neither comparison entails the other. Each implication can hold with its premise granted while the parallel implication fails. -/
namespace Talmud.TwoInferencesOfThePassersby
open Catalog

def words : List String := ["אמר", "רבי", "יוחנן", "משום", "רבי", "שמעון", "בן", "יהוצדק", "מוטב", "שתעקר", "אות", "אחת", "מן", "התורה", "ויתקדש", "שם", "שמים", "בפרהסיא", "שהיו", "עוברים", "ושבים", "אומרים", "מה", "טיבן", "של", "אלו", "הללו", "בני", "מלכים", "הם", "ומה", "עשו", "פשטו", "ידיהם", "בגרים", "גרורים", "אמרו", "אין", "לך", "אומה", "שראויה", "להדבק", "בה", "כזו", "ומה", "בני", "מלכים", "כך", "בני", "הדיוטות", "על", "אחת", "כמה", "וכמה", "ומה", "גרים", "גרורים", "כך", "ישראל", "על", "אחת", "כמה", "וכמה"]

def bothInferences (royal ordinary strangers israel : Bool) := (royal → ordinary) ∧ (strangers → israel)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-shimon-b-yehotsadak» then decide ((words.drop 4).take 4 = ["רבי", "שמעון", "בן", "יהוצדק"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-yehotsadak» = true ∧
     (words.drop 44).take 10 = ["ומה", "בני", "מלכים", "כך", "בני", "הדיוטות", "על", "אחת", "כמה", "וכמה"] ∧
     (words.drop 54).take 9 = ["ומה", "גרים", "גרורים", "כך", "ישראל", "על", "אחת", "כמה", "וכמה"]) ∧
    (bothInferences true a true b ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  simp [bothInferences]

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-yehotsadak» = true ∧
     (words.drop 44).take 6 = ["ומה", "בני", "מלכים", "כך", "בני", "הדיוטות"] ∧
     (words.drop 54).take 5 = ["ומה", "גרים", "גרורים", "כך", "ישראל"]) ∧
    (bothInferences true true false false ∧ bothInferences false false true true ∧ ¬ bothInferences true true true false ∧ ¬ bothInferences true false true true) := by
  refine ⟨by decide, ?_⟩
  simp [bothInferences]

end Talmud.TwoInferencesOfThePassersby
