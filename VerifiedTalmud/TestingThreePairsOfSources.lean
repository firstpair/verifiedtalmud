import VerifiedTalmud.Catalog
/-! 54a:16–17. Group the aunts as one source. The brother’s wife and the aunts share kinship. Niddah and the aunts share automatic onset. Test transfer of the rule concerning the initial stage. Rav Aḥa son of Rav Ika challenges the remaining pair at 54a:18 on the duration of the prohibiting factor. Mark only the pairs targeted in the discussion, without assuming that his objection stands. -/
namespace Talmud.TestingThreePairsOfSources
open Catalog

def paragraph16 : List String := ["מחדא", "לא", "אתיא", "תיתי", "[חדא]", "מתרתי", "מהי", "תיתי", "תיתי", "מאשת", "אח", "ואחות", "אב", "ואחות", "אם", "מה", "להנך", "שכן", "אסורין", "משום", "שאר"]
def paragraph17 : List String := ["אלא", "תיתי", "מנדה", "ואחות", "אב", "ואחות", "אם", "מה", "להנך", "שכן", "איסור", "הבא", "מאליו", "אלא", "תיתי", "מנדה", "ואשת", "אח", "דמאי", "פרכת"]

def words : List String := paragraph16 ++ paragraph17
def context54ap18 : List String := ["מתקיף", "לה", "רב", "אחא", "בריה", "דרב", "איקא", "מה", "לנדה", "ואשת", "אח", "שכן", "אין", "להם", "היתר", "בחיי", "אוסרן", "תאמר", "באשת", "איש", "שכן", "יש", "לה", "היתר", "בחיי", "אוסרה"]
inductive Pairing where
  | brotherAunts | niddahAunts | niddahBrother
  deriving DecidableEq
def relation (p : Pairing) := p == .brotherAunts
def automatic (p : Pairing) := p == .niddahAunts
def further (p : Pairing) := p == .niddahBrother
def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rav-iqa» then decide ((context54ap18.drop 2).take 5 = ["רב", "אחא", "בריה", "דרב", "איקא"]) else
  false

theorem textualCase (p : Pairing) :
    ((words.drop 0).take 6 = ["מחדא", "לא", "אתיא", "תיתי", "[חדא]", "מתרתי"] ∧
     (words.drop 9).take 6 = ["מאשת", "אח", "ואחות", "אב", "ואחות", "אם"] ∧
     (words.drop 17).take 4 = ["שכן", "אסורין", "משום", "שאר"] ∧
     (words.drop 23).take 5 = ["מנדה", "ואחות", "אב", "ואחות", "אם"] ∧
     (words.drop 30).take 4 = ["שכן", "איסור", "הבא", "מאליו"]) ∧
    ((relation p = false ∧ automatic p = false) ↔ p = .niddahBrother) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Pairing) :
    (inPassage «rav-aha-b-rav-iqa» = true ∧
     (words.drop 34).take 7 = ["אלא", "תיתי", "מנדה", "ואשת", "אח", "דמאי", "פרכת"]) ∧
    (((context54ap18.drop 11).take 6 = ["שכן", "אין", "להם", "היתר", "בחיי", "אוסרן"]) ∧ (relation p = false → automatic p = false → further p = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TestingThreePairsOfSources
