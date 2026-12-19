import VerifiedTalmud.Catalog
/-! 73a:1, 73a:7. Assume a case normally requiring sunset after immersion. For the red heifer the verse is read as allowing one who immersed that day, even before sunset. For the challenge to Rav Sheshet, grant the premise that a list of distinctions does not omit just one. The proposed omission therefore needs another, such as the rule about disposal in impurity. -/
namespace Talmud.HeiferAndIncompleteLists
open Catalog

def paragraph1 : List String := ["(במדבר", "יט,", "יט)", "והזה", "הטהור", "על", "הטמא", "טהור", "מכלל", "שהוא", "טמא", "לימד", "על", "טבול", "יום", "שכשר", "בפרה"]
def paragraph7 : List String := ["תנא", "ושייר", "ומאי", "שייר", "דהאי", "שייר"]

def words : List String := paragraph1 ++ paragraph7
def context73ap2 : List String := ["בעו", "מיניה", "מרב", "ששת", "ערל", "מהו", "במעשר", "כי", "היכי", "דיליף", "פסח", "ממעשר", "לענין", "אנינות", "יליף", "נמי", "מעשר", "מפסח", "לענין", "ערלות"]
def context73ap6 : List String := ["ואם", "איתא", "ניתני", "ערל", "אסור", "בהן", "מה", "שאין", "כן", "במעשר"]
def context73ap9 : List String := ["ואילו", "אסור", "לבער", "מהן", "בטומאה"]
def eligible (immersed nightfall ordinary : Bool) := immersed && (nightfall || !ordinary)
def omissions (question other : Nat) := decide (2 ≤ question + other)
def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((context73ap2.drop 2).take 2 = ["מרב", "ששת"]) else
  false

theorem sprinkler (sunset : Bool) :
    ((words.drop 11).take 6 = ["לימד", "על", "טבול", "יום", "שכשר", "בפרה"]) ∧
    (eligible true sunset false = true ∧ eligible true sunset true = sunset) := by
  refine ⟨by decide, ?_⟩
  cases sunset <;> decide

theorem list (n : Nat) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 17).take 6 = ["תנא", "ושייר", "ומאי", "שייר", "דהאי", "שייר"]) ∧
    (((context73ap6.drop 2).take 4 = ["ניתני", "ערל", "אסור", "בהן"] ∧ (context73ap9.drop 0).take 5 = ["ואילו", "אסור", "לבער", "מהן", "בטומאה"]) ∧ (omissions 1 n = true ↔ 0 < n)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [omissions]
  omega

end Talmud.HeiferAndIncompleteLists
