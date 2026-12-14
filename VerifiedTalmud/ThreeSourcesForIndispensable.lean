import VerifiedTalmud.Catalog
/-! 5b:2–3. Each flag marks one proposed source: the analogy of the opening, the charge to keep, and the phrase of command. Each of the three phrases receives its own lesson. -/
namespace Talmud.ThreeSourcesForIndispensable
open Catalog

def paragraph2 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "יליף", "פתח", "פתח", "רב", "משרשיא", "אמר", "(ויקרא", "ח,", "לה)", "ושמרתם", "את", "משמרת", "ה'", "עכובא", "רב", "אשי", "אמר", "(ויקרא", "ח,", "לה)", "כי", "כן", "צויתי", "עכובא"]
def paragraph3 : List String := ["ת\"ר", "כי", "כן", "צויתי", "(ויקרא", "י,", "יח)", "כאשר", "צויתי", "(ויקרא", "י,", "טו)", "כאשר", "צוה", "ה'", "כי", "כן", "צויתי", "באנינות", "יאכלוה", "כאשר", "צויתי", "בשעת", "מעשה", "אמר", "להם", "כאשר", "צוה", "ה'", "ולא", "מאלי", "אני", "אומר"]

def words : List String := paragraph2 ++ paragraph3
abbrev derived (opening charge soCommanded : Bool) := opening || charge || soCommanded

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 1).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  if p = «rav-mesharshiya» then decide ((words.drop 8).take 2 = ["רב", "משרשיא"]) else
  if p = «rav-ashi» then decide ((words.drop 19).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (a b c : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 5).take 3 = ["יליף", "פתח", "פתח"] ∧
     (words.drop 14).take 3 = ["ושמרתם", "את", "משמרת"] ∧
     (words.drop 25).take 4 = ["כי", "כן", "צויתי", "עכובא"]) ∧
    (derived a b c = false ↔ a = false ∧ b = false ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

theorem consequence (x y z : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 25).take 3 = ["כי", "כן", "צויתי"] ∧
     (words.drop 36).take 2 = ["כאשר", "צויתי"] ∧
     (words.drop 41).take 2 = ["כאשר", "צוה"]) ∧
    (x = 1 → y = 1 → z = 1 → x + y + z = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThreeSourcesForIndispensable
