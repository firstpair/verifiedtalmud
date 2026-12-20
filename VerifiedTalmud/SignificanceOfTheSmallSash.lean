import VerifiedTalmud.Catalog
/-! 103b:15. Compare Rav Yehuda son of Rabbi Ḥiyya with the size test reported by Rava from Rav Ḥisda. The proposed extra significance can affect a small item outside the normal clothing area and nowhere else in this test. Keep the separate issue with Rabbi Yoḥanan visible. Outside the clothing area the proposed exception leaves the regular size comparison untouched for an ordinary piece. No claim equates extra vestments and interposition in general. -/
namespace Talmud.SignificanceOfTheSmallSash
open Catalog

def words : List String := ["שאני", "צלצול", "קטן", "דחשיב"]
def context103bp9 : List String := ["גמ׳", "אמר", "רב", "יהודה", "בריה", "דרבי", "חייא", "לא", "שנו", "אלא", "גמי", "אבל", "צלצול", "קטן", "הוי", "יתור", "בגדים"]
def context103bp13 : List String := ["ופליגא", "דרבא", "דאמר", "רבא", "אמר", "רב", "חסדא", "במקום", "בגדים", "אפילו", "נימא", "אחת", "חוצצת", "שלא", "במקום", "בגדים", "שלש", "על", "שלש", "חוצצות", "פחות", "משלש", "על", "שלש", "אינן", "חוצצות"]
def context103bp10 : List String := ["ורבי", "יוחנן", "אמר", "לא", "אמרו", "יתור", "בגדים", "אלא", "במקום", "בגדים", "אבל", "שלא", "במקום", "בגדים", "לא", "הוי", "יתור", "בגדים"]


def intervenes (garmentSite fullSize intrinsicallySignificant : Bool) :=
  garmentSite || fullSize || intrinsicallySignificant

def inPassage (p : Person) : Bool :=
  if p = «yehudah-b-hiyya» then decide ((context103bp9.drop 3).take 4 = ["יהודה", "בריה", "דרבי", "חייא"]) else
  if p = «rava» then decide ((context103bp13.drop 2).take 2 = ["דאמר", "רבא"]) else
  if p = «rav-chisda» then decide ((context103bp13.drop 4).take 3 = ["אמר", "רב", "חסדא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context103bp10.drop 1).take 2 = ["יוחנן", "אמר"]) else
  false

theorem size (g f : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «yehudah-b-hiyya» = true ∧
     (context103bp13.drop 20).take 6 = ["פחות", "משלש", "על", "שלש", "אינן", "חוצצות"] ∧
     (words.drop 0).take 4 = ["שאני", "צלצול", "קטן", "דחשיב"]) ∧
    (intervenes g f true ≠ intervenes g f false ↔ g = false ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases f <;> decide

theorem otherIssue (f : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-chisda» = true ∧
     (context103bp13.drop 20).take 6 = ["פחות", "משלש", "על", "שלש", "אינן", "חוצצות"] ∧
     (words.drop 1).take 3 = ["צלצול", "קטן", "דחשיב"]) ∧
    (intervenes false f false = f ∧ intervenes false false true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.SignificanceOfTheSmallSash
