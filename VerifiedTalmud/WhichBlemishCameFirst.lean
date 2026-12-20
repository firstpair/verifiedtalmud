import VerifiedTalmud.Catalog
/-! 9a:3. For a blemished source animal use strict priority of consecration as the deciding condition. Coincidence is treated as failing strict priority. The question concerns effect only. Hold the act and other facts fixed and consider a hypothetical later onset. The gap plus one is the first delay that reverses a nonqualifying order. -/
namespace Talmud.WhichBlemishCameFirst
open Catalog

def words : List String := ["שנאמר", "(ויקרא", "כז,", "י)", "לא", "יחליפנו", "ולא", "ימיר", "אותו", "טוב", "ברע", "או", "רע", "בטוב", "ואיזהו", "טוב", "ברע", "בעלי", "מומין", "שקדם", "הקדישן", "את", "מומן"]
def context9ap2 : List String := ["מתני׳", "ממירין", "מן", "הצאן", "על", "הבקר", "ומן", "הבקר", "על", "הצאן", "ומן", "הכבשים", "על", "העזים", "ומן", "העזים", "על", "הכבשים", "מן", "הזכרים", "על", "הנקבות", "ומן", "הנקבות", "על", "הזכרים", "מן", "התמימים", "על", "בעלי", "מומין", "מן", "בעלי", "מומין", "על", "התמימים"]


def substitute (dedication defect : Nat) := decide (dedication < defect)

theorem strictPriority (c d : Nat) :
    ((context9ap2.drop 26).take 10 = ["מן", "התמימים", "על", "בעלי", "מומין", "מן", "בעלי", "מומין", "על", "התמימים"] ∧
     (words.drop 9).take 5 = ["טוב", "ברע", "או", "רע", "בטוב"]) ∧
    (substitute c d = false ↔ d ≤ c) := by
  refine ⟨by decide, ?_⟩
  simp [substitute] <;> omega

theorem delayOfBlemish (d c k : Nat) :
    ((words.drop 17).take 6 = ["בעלי", "מומין", "שקדם", "הקדישן", "את", "מומן"]) ∧
    (d ≤ c → (substitute c (d + k) = true ↔ c - d + 1 ≤ k)) := by
  refine ⟨by decide, ?_⟩
  simp [substitute] <;> omega

end Talmud.WhichBlemishCameFirst
