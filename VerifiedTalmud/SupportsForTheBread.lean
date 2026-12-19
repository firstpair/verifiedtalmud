import VerifiedTalmud.Catalog
/-! 94b:3–5, 94b:7. Require ledges for the rods and rounded supports for Rabbi Yoḥanan’s form. Rabbi Ḥanina’s box still uses supports against the weight without those adaptations. Use Rabbi Abba bar Mamal’s distinction between tabletop and ground. Rabbi Yehuda’s reciprocal stabilization is assigned to Rabbi Yoḥanan’s tabletop case. -/
namespace Talmud.SupportsForTheBread
open Catalog

def paragraph3 : List String := ["בשלמא", "למאן", "דאמר", "כמין", "תיבה", "פרוצה", "היינו", "דהוו", "יתבי", "קנים", "אלא", "למאן", "דאמר", "כמין", "ספינה", "רוקדת", "קנים", "היכי", "הוו", "יתבי", "מורשא", "עביד", "להו"]
def paragraph4 : List String := ["בשלמא", "למאן", "דאמר", "כמין", "תיבה", "פרוצה", "היינו", "דסמכי", "ליה", "סניפין", "ללחם", "אלא", "למאן", "דאמר", "כמין", "ספינה", "רוקדת", "היכי", "סמכי", "ליה", "סניפין", "ללחם", "דעגיל", "להו", "מיעגל"]
def paragraph5 : List String := ["בשלמא", "למאן", "דאמר", "כמין", "ספינה", "רוקדת", "היינו", "דבעינן", "סניפין", "אלא", "למאן", "דאמר", "כמין", "תיבה", "פרוצה", "סניפין", "למה", "לי", "אגב", "יוקרא", "דלחם", "תלח"]
def paragraph7 : List String := ["כמאן", "אזלא", "הא", "דאמר", "ר'", "יהודה", "הלחם", "מעמיד", "את", "הסניפין", "והסניפין", "מעמידין", "את", "הלחם", "כמאן", "דאמר", "כמין", "ספינה", "רוקדת"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph7
def context94bp1 : List String := ["רבי", "חנינא", "אמר", "כמין", "תיבה", "פרוצה", "ר'", "יוחנן", "אמר", "כמין", "ספינה", "רוקדת"]
def context94bp6 : List String := ["בשלמא", "למאן", "דאמר", "כמין", "ספינה", "רוקדת", "סניפין", "על", "גבי", "שלחן", "מונחין", "אלא", "למאן", "דאמר", "כמין", "תיבה", "פרוצה", "סניפין", "היכא", "מנח", "להו", "אארעא", "מנח", "להו", "אין", "דאמר", "רבי", "אבא", "בר", "ממל", "לדברי", "האומר", "כמין", "ספינה", "רוקדת", "סניפין", "על", "גבי", "שלחן", "מונחין", "לדברי", "האומר", "כמין", "תיבה", "פרוצה", "סניפין", "על", "גבי", "קרקע", "מונחין"]
def context94bp7 : List String := ["כמאן", "אזלא", "הא", "דאמר", "ר'", "יהודה", "הלחם", "מעמיד", "את", "הסניפין", "והסניפין", "מעמידין", "את", "הלחם", "כמאן", "דאמר", "כמין", "ספינה", "רוקדת"]
def supports (boat ledge curved : Bool) := !boat || (ledge && curved)
def mutualFit (onTable steadies : Bool) := onTable && steadies
def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((context94bp1.drop 0).take 6 = ["רבי", "חנינא", "אמר", "כמין", "תיבה", "פרוצה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context94bp1.drop 6).take 6 = ["ר'", "יוחנן", "אמר", "כמין", "ספינה", "רוקדת"]) else
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((context94bp6.drop 26).take 4 = ["רבי", "אבא", "בר", "ממל"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context94bp7.drop 3).take 3 = ["דאמר", "ר'", "יהודה"]) else
  false

theorem twoAdjustments (ledge curve : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 20).take 3 = ["מורשא", "עביד", "להו"] ∧
     (words.drop 45).take 3 = ["דעגיל", "להו", "מיעגל"] ∧
     (words.drop 66).take 4 = ["אגב", "יוקרא", "דלחם", "תלח"]) ∧
    (supports true ledge curve = (ledge && curve) ∧ supports false ledge curve = true) := by
  refine ⟨by decide, ?_⟩
  cases ledge <;> cases curve <;> decide

theorem mutualSupport  :
    (inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 76).take 8 = ["הלחם", "מעמיד", "את", "הסניפין", "והסניפין", "מעמידין", "את", "הלחם"]) ∧
    (mutualFit true true = true ∧ mutualFit false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SupportsForTheBread
