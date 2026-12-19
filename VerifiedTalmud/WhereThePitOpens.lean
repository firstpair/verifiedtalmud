import VerifiedTalmud.Catalog
/-! 49b:15. Encode the three spatial arrangements, with the other private domain distinct. This tests membership in the mishna’s list of liabilities and leaves unlisted cases open. Rabba identifies agreement between Rabbi Yishmael and Rabbi Akiva about liability for a pit in the public domain. Intersect the listed cases with openings there. -/
namespace Talmud.WhereThePitOpens
open Catalog

def words : List String := ["מתני׳", "החופר", "בור", "ברה\"י", "ופתחו", "לרה\"ר", "או", "ברה\"ר", "ופתחו", "לרה\"י", "ברה\"י", "ופתחו", "לרה\"י", "אחר", "חייב:"]

def context49bp16 : List String := ["גמ׳", "ת\"ר", "החופר", "בור", "ברה\"י", "ופתחו", "לרה\"ר", "(ברה\"ר", "ופתחו", "לרה\"י)", "חייב", "וזהו", "בור", "האמור", "בתורה", "דברי", "ר'", "ישמעאל", "ר\"ע", "אומר", "הפקיר", "רשותו", "ולא", "הפקיר", "בורו", "זהו", "בור", "האמור", "בתורה"]
def context49bp17 : List String := ["אמר", "רבה", "בבור", "ברה\"ר", "כ\"ע", "לא", "פליגי", "דמיחייב", "מ\"ט", "אמר", "קרא", "(שמות", "כא,", "לג)", "כי", "יפתח", "וכי", "יכרה", "אם", "על", "פתיחה", "חייב", "על", "כרייה", "לא", "כל", "שכן", "אלא", "שעל", "עסקי", "פתיחה", "ועל", "עסקי", "כרייה", "באה", "לו", "לא", "נחלקו", "אלא"]
inductive Domain where
  | common | own | other
  deriving DecidableEq
def listed : Domain → Domain → Bool
  | .own, .common | .common, .own | .own, .other => true
  | _, _ => false
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((context49bp16.drop 15).take 3 = ["דברי", "ר'", "ישמעאל"]) else
  if p = «rabbi-akiva» then decide ((context49bp16.drop 18).take 2 = ["ר\"ע", "אומר"]) else
  if p = «rabbah-b-nachmani» then decide ((context49bp17.drop 0).take 2 = ["אמר", "רבה"]) else
  false

theorem textualCase (origin mouth : Domain) :
    ((words.drop 1).take 5 = ["החופר", "בור", "ברה\"י", "ופתחו", "לרה\"ר"] ∧
     (words.drop 6).take 4 = ["או", "ברה\"ר", "ופתחו", "לרה\"י"] ∧
     (words.drop 10).take 5 = ["ברה\"י", "ופתחו", "לרה\"י", "אחר", "חייב:"]) ∧
    ((listed origin mouth = true ∧ origin ≠ .common ∧ mouth ≠ .common) ↔ origin = .own ∧ mouth = .other) := by
  refine ⟨by decide, ?_⟩
  cases origin <;> cases mouth <;> decide

theorem consequence (o m : Domain) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 4).take 2 = ["ופתחו", "לרה\"ר"]) ∧
    (((context49bp17.drop 2).take 6 = ["בבור", "ברה\"ר", "כ\"ע", "לא", "פליגי", "דמיחייב"]) ∧ ((listed o m = true ∧ m = .common) ↔ o = .own ∧ m = .common)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases o <;> cases m <;> decide

end Talmud.WhereThePitOpens
