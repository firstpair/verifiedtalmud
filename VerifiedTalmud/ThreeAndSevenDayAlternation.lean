import VerifiedTalmud.Catalog
import VerifiedTalmud.UncertaintyAndAComplicatedPattern
/-! 54a:1, 54a:7, 54a:10. Apply the distinction to the transition from Rabbi Yehoshua’s question to cases with known dates. Correcting an error resolves the difficulty exactly when no schedule problem remains. In the first twelve days place the two relevant sightings on days eight and nine and reserve day ten for observation. After the next full three-day run the alternating three clear days cannot supply seven consecutive clear days. In each block take days eight through fourteen as the available interval. The seven clear days in the second half are devoted to counting. Count the completed windows in any prefix, including a partial final block. -/
namespace Talmud.ThreeAndSevenDayAlternation
open Catalog

def paragraph1 : List String := ["שוטות", "נינהו", "טועות", "נינהו", "אלא", "תני", "טועות"]
def paragraph7 : List String := ["שלשה", "ימים", "טמאין", "ושלשה", "ימים", "טהורין", "משמשת", "שני", "ימים", "ושוב", "אינה", "משמשת", "לעולם"]
def paragraph10 : List String := ["שבעה", "ימים", "טמאין", "ושבעה", "ימים", "טהורין", "משמשת", "רביע", "ימיה", "מתוך", "כ\"ח", "ימים"]
def context53bp21 : List String := ["א\"ר", "יהושע", "עד", "שאתם", "מתקנין", "את", "השוטות", "כו'", "הני"]
def context54ap2 : List String := ["דתניא", "יום", "אחד", "טמא", "ויום", "אחד", "טהור", "משמשת", "שמיני", "ולילו", "עמו"]
def words : List String := paragraph1 ++ paragraph7 ++ paragraph10

open UncertaintyAndAComplicatedPattern
def firstWindow (d : Nat) : Prop := 10 < d ∧ d ≤ 12
def quarter (n : Nat) := 7 * (n / 28) + min 7 (n % 28 - 7)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((context53bp21.drop 1).take 3 = ["יהושע", "עד", "שאתם"]) else
  false

theorem reason (c : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (context54ap2.drop 1).take 6 = ["יום", "אחד", "טמא", "ויום", "אחד", "טהור"] ∧
     (words.drop 2).take 5 = ["טועות", "נינהו", "אלא", "תני", "טועות"]) ∧
    (needsHelp false c ≠ needsHelp true c ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem threeDays (d : Nat) :
    ((words.drop 7).take 13 = ["שלשה", "ימים", "טמאין", "ושלשה", "ימים", "טהורין", "משמשת", "שני", "ימים", "ושוב", "אינה", "משמשת", "לעולם"]) ∧
    ((firstWindow d ↔ d = 11 ∨ d = 12) ∧ ((d+3) - d < 7)) := by
  refine ⟨by decide, ?_⟩
  unfold firstWindow
  omega

theorem oneQuarter (n : Nat) :
    ((words.drop 20).take 12 = ["שבעה", "ימים", "טמאין", "ושבעה", "ימים", "טהורין", "משמשת", "רביע", "ימיה", "מתוך", "כ\"ח", "ימים"]) ∧
    (quarter (n+28) = quarter n + 7 ∧ quarter 28 * 4 = 28) := by
  refine ⟨by decide, ?_⟩
  unfold quarter
  omega

end Talmud.ThreeAndSevenDayAlternation
