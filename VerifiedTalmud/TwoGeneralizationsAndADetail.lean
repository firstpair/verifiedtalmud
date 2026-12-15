import VerifiedTalmud.Catalog
/-! 5a:4–5. Place the detail between them and read them as generalization, detail and generalization. The flag marks that the detail is placed between; the Nat counts the generalizations. Ravina, who reports it, is left unnamed because the catalog does not settle which Ravina. Rabbi (Yehuda HaNasi) expounds generalizations and details, so the mishna on oaths, which uses amplification and restriction, follows Rabbi Akiva without being Rabbi’s own view. -/
namespace Talmud.TwoGeneralizationsAndADetail
open Catalog

def paragraph4 : List String := ["ורבנן", "אמר", "רבינא", "כדאמרי", "במערבא", "כל", "מקום", "שאתה", "מוצא", "שתי", "כללות", "הסמוכות", "זה", "לזה", "הטל", "פרט", "ביניהן", "ודונם", "בכלל", "ופרט"]
def paragraph5 : List String := ["השתא", "דאמרת", "רבי", "כללי", "ופרטי", "דריש", "בעל", "כורחיך", "קשיא", "שבועות", "אלא", "בשבועות", "נסיב", "אליבא", "דר'", "עקיבא", "וליה", "לא", "סבירא", "ליה:"]

def words : List String := paragraph4 ++ paragraph5
abbrev klalUfrat (generalizations : Nat) (detailBetween : Bool) : Bool := decide (generalizations = 2) && detailBetween
abbrev expounds : Person := «rabi»
abbrev oathsFollow : Person := «rabbi-akiva»

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 22).take 1 = ["רבי"]) else
  if p = «rabbi-akiva» then decide ((words.drop 34).take 2 = ["דר'", "עקיבא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 14).take 6 = ["הטל", "פרט", "ביניהן", "ודונם", "בכלל", "ופרט"]) ∧
    (klalUfrat 2 d = d ∧ klalUfrat 1 d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 30).take 6 = ["אלא", "בשבועות", "נסיב", "אליבא", "דר'", "עקיבא"]) ∧
    (expounds = «rabi» ∧ oathsFollow = «rabbi-akiva» ∧ expounds ≠ oathsFollow ∧ klalUfrat 2 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoGeneralizationsAndADetail
