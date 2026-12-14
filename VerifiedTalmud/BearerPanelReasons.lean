import VerifiedTalmud.Catalog
/-! 5b:9–10. The dispute concerns two or three people before whom the bearer hands over the document. The proposal pairs the expertise reason with two and the witness reason with three. Rabbi Yoḥanan gives the witness reason yet is cited for two. -/
namespace Talmud.BearerPanelReasons
open Catalog

def paragraph9 : List String := ["לימא", "בהא", "קמיפלגי", "דמאן", "דאמר", "בפני", "שנים", "קסבר", "לפי", "שאין", "בקיאין", "לשמה", "ומאן", "דאמר", "בפני", "שלשה", "קסבר", "לפי", "שאין", "עדים", "מצויין", "לקיימו"]
def paragraph10 : List String := ["ותסברא", "הא", "מדר'", "יהושע", "בן", "לוי", "אמר", "לפי", "שאין", "בקיאין", "לשמה", "רבי", "יוחנן", "אמר", "לפי", "שאין", "עדים", "מצויין", "לקיימו", "והכא", "היכי", "קאמר", "ר'", "יוחנן", "בפני", "שנים"]

def words : List String := paragraph9 ++ paragraph10
abbrev fitsProposal (expertise two : Bool) := expertise == two

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 25).take 3 = ["יהושע", "בן", "לוי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 33).take 3 = ["רבי", "יוחנן", "אמר"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 2 = ["בפני", "שנים"] ∧
     (words.drop 14).take 2 = ["בפני", "שלשה"]) ∧
    (a = 2 → b = 3 → b = a + 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 36).take 8 = ["לפי", "שאין", "עדים", "מצויין", "לקיימו", "והכא", "היכי", "קאמר"]) ∧
    (fitsProposal false true = false ∧ fitsProposal true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BearerPanelReasons
