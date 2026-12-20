import VerifiedTalmud.Catalog
/-! 3a:9, 3a:12. Use the two primary families and the distinction between a primary and its derivative. The assigned number uniquely determines both coordinates. Both proposed attributions allow a mixed list. Take the objection’s premise that all four entries must carry liability. Even one exemption makes that impossible. -/
namespace Talmud.TheForceOfTheFourShades
open Catalog

def paragraph9 : List String := ["מראות", "נגעים", "שנים", "שהן", "ארבעה", "שנים", "שאת", "ובהרת", "שהן", "ארבעה", "שאת", "ותולדתה", "בהרת", "ותולדתה"]
def paragraph12 : List String := ["לפטור"]
def context3ap10 : List String := ["מני", "מתניתין", "לא", "רבי", "ישמעאל", "ולא", "ר'", "עקיבא", "אי", "רבי", "ישמעאל", "האמר", "אינו", "חייב", "אלא", "על", "העתיד", "לבוא", "אי", "ר'", "עקיבא", "האמר", "על", "העלם", "טומאה", "הוא", "חייב", "ואינו", "חייב", "על", "העלם", "מקדש"]
def context3ap11 : List String := ["איבעית", "אימא", "רבי", "ישמעאל", "איבעית", "אימא", "ר'", "עקיבא", "איבעית", "אימא", "רבי", "ישמעאל", "מהן", "לחיוב", "ומהן", "לפטור", "ואיבעית", "אימא", "רבי", "עקיבא", "מהן", "לחיוב", "ומהן", "לפטור"]
def context3bp1 : List String := ["הא", "דומיא", "דמראות", "נגעים", "קתני", "מה", "התם", "כולהו", "לחיובא", "אף", "הכא", "נמי", "כולהו", "לחיובא"]
def words : List String := paragraph9 ++ paragraph12

def shadeNumber (baheret derivative : Bool) : Nat :=
  (if baheret then 2 else 0) + (if derivative then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((context3ap10.drop 3).take 2 = ["רבי", "ישמעאל"]) else
  if p = «rabbi-akiva» then decide ((context3ap10.drop 6).take 2 = ["ר'", "עקיבא"]) else
  false

theorem fourDistinct (a b c d : Bool) :
    ((words.drop 5).take 9 = ["שנים", "שאת", "ובהרת", "שהן", "ארבעה", "שאת", "ותולדתה", "בהרת", "ותולדתה"]) ∧
    (shadeNumber a b = shadeNumber c d ↔ a = c ∧ b = d) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem classificationOrCharge (liable exempt : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (context3ap11.drop 12).take 4 = ["מהן", "לחיוב", "ומהן", "לפטור"] ∧
     (context3bp1.drop 5).take 9 = ["מה", "התם", "כולהו", "לחיובא", "אף", "הכא", "נמי", "כולהו", "לחיובא"] ∧
     (words.drop 14).take 1 = ["לפטור"]) ∧
    (liable + exempt = 4 → (liable = 4 ↔ exempt = 0) ∧ (0 < exempt → liable ≤ 3)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TheForceOfTheFourShades
