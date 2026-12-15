import VerifiedTalmud.Catalog
/-! 30a:11. The first flag says the person lives in Rabbi Yehuda’s locale, the second that the matter is the Sabbatical Year. There the Sabbatical Year was treated as graver than tithes. A man insulted by his fellow answered that at least he never ate Sabbatical produce as his fellow did: in that locale the Sabbatical Year was the graver sin. -/
namespace Talmud.SabbaticalGraverInRabbiYehudasPlace
open Catalog

def words : List String := ["מאן", "חכמים", "רבי", "יהודה", "דבאתריה", "דר'", "יהודה", "שביעית", "חמירא", "להו", "דההוא", "דהוה", "קרי", "ליה", "לחבריה", "דיירא", "בר", "דיירתא", "א\"ל", "תיתי", "לי", "דלא", "אכלי", "פירות", "שביעית", "כוותך"]

abbrev graver (yehudaLocale sabbatical : Bool) : Bool := yehudaLocale && sabbatical

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 2).take 8 = ["רבי", "יהודה", "דבאתריה", "דר'", "יהודה", "שביעית", "חמירא", "להו"]) ∧
    (graver true s = s ∧ graver false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 19).take 7 = ["תיתי", "לי", "דלא", "אכלי", "פירות", "שביעית", "כוותך"]) ∧
    (graver true true = true ∧ graver false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SabbaticalGraverInRabbiYehudasPlace
