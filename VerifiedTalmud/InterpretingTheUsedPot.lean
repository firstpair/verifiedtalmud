import VerifiedTalmud.Catalog
/-! 112a:14. The discussion interprets a metaphor in the advice attributed to Rabbi Akiva for Rabbi Shimon. This models the readings of the advice, without making a rule of marriage. The second reading extends the comparison to a widow. The supporting explanation continues at 112b:1. -/
namespace Talmud.InterpretingTheUsedPot
open Catalog

def words : List String := ["לא", "תבשל", "בקדירה", "שבישל", "בה", "חבירך", "מאי", "ניהו", "גרושה", "בחיי", "בעלה", "דאמר", "מר", "גרוש", "שנשא", "גרושה", "ארבע", "דעות", "במטה", "ואי", "בעית", "אימא", "אפילו", "באלמנה", "לפי"]

def context112ap12 : List String := ["חמשה", "דברים", "צוה", "ר\"ע", "את", "רבי", "שמעון", "בן", "יוחי", "כשהיה", "חבוש", "בבית", "האסורין", "אמר", "לו", "רבי", "למדני", "תורה", "אמר", "איני", "מלמדך", "אמר", "לו", "אם", "אין", "אתה", "מלמדני", "אני", "אומר", "ליוחי", "אבא", "ומוסרך", "למלכות", "אמר", "לו", "בני", "יותר", "ממה", "שהעגל", "רוצה", "לינק", "פרה", "רוצה", "להניק", "אמר", "לו", "ומי", "בסכנה", "והלא", "עגל", "בסכנה"]
def context112bp1 : List String := ["שאין", "כל", "אצבעות", "שוות"]
inductive CaseKind where
  | divorcedWithLivingEx | widowed | noPriorMarriage
  deriving DecidableEq
def included (broader : Bool) : CaseKind → Bool
  | .divorcedWithLivingEx => true
  | .widowed => broader
  | .noPriorMarriage => false
def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((context112ap12.drop 2).take 2 = ["צוה", "ר\"ע"]) else
  if p = «shimon-bar-yochai» then decide ((context112ap12.drop 5).take 4 = ["רבי", "שמעון", "בן", "יוחי"]) else
  false

theorem textualCase (c : CaseKind) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 6 = ["לא", "תבשל", "בקדירה", "שבישל", "בה", "חבירך"] ∧
     (words.drop 8).take 3 = ["גרושה", "בחיי", "בעלה"]) ∧
    (((context112bp1.drop 0).take 4 = ["שאין", "כל", "אצבעות", "שוות"]) ∧ ((included true c = true ∧ included false c = true) ↔ c = .divorcedWithLivingEx)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : CaseKind) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 19).take 6 = ["ואי", "בעית", "אימא", "אפילו", "באלמנה", "לפי"]) ∧
    (((context112bp1.drop 0).take 4 = ["שאין", "כל", "אצבעות", "שוות"]) ∧ (included true c ≠ included false c ↔ c = .widowed)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.InterpretingTheUsedPot
