import VerifiedTalmud.Catalog
import VerifiedTalmud.TwoListsOfRitesOverLeaven
/-! 64a:4, 64a:11. Within the two reports of Rabbi Shimon distinguish the fourteenth from the intermediate days for pinching. Burning depends separately on comparison with slaughter. Recover both settings from the observed answers for these two rites. The first group hears a blast, a broken sound and a blast. Assume that sequence once per group, with no other signals counted. Determine when twice the first group’s count remains after the completed groups. -/
namespace Talmud.TheIndependentBurningDispute
open Catalog

def paragraph4 : List String := ["הקטרה", "אהקטרה", "נמי", "לא", "קשיא", "תנאי", "היא", "דאיכא", "דמקיש", "הקטרה", "לשחיטה", "ואיכא", "מאן", "דלא", "מקיש:"]
def paragraph11 : List String := ["מתני׳", "הפסח", "נשחט", "בשלש", "כתות", "שנאמר", "(שמות", "יב,", "ו)", "ושחטו", "אותו", "כל", "קהל", "עדת", "ישראל", "קהל", "ועדה", "וישראל", "נכנסה", "כת", "הראשונה", "נתמלאה", "העזרה", "נעלו", "דלתות", "העזרה", "תקעו", "הריעו", "ותקעו"]
def context64ap3 : List String := ["אלא", "הא", "והא", "ר\"ש", "מליקה", "אמליקה", "לא", "קשיא", "כאן", "בארבעה", "עשר", "כאן", "בחולו", "של", "מועד", "ואידי", "ואידי", "ר\"ש", "היא"]
def words : List String := paragraph4 ++ paragraph11

open TwoListsOfRitesOverLeaven
def completedSounds (groups : Nat) := 3*groups

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context64ap3.drop 15).take 4 = ["ואידי", "ואידי", "ר\"ש", "היא"]) else
  false

theorem recoverSettings (day analog d a : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (context64ap3.drop 8).take 7 = ["כאן", "בארבעה", "עשר", "כאן", "בחולו", "של", "מועד"] ∧
     (words.drop 5).take 10 = ["תנאי", "היא", "דאיכא", "דמקיש", "הקטרה", "לשחיטה", "ואיכא", "מאן", "דלא", "מקיש:"]) ∧
    ((liable day analog .pinch = liable d a .pinch ∧ liable day analog .burn = liable d a .burn) ↔ day = d ∧ analog = a) := by
  refine ⟨by decide, ?_⟩
  cases day <;> cases analog <;> cases d <;> cases a <;> decide

theorem firstGroup (g : Nat) :
    ((words.drop 16).take 4 = ["הפסח", "נשחט", "בשלש", "כתות"] ∧
     (words.drop 38).take 6 = ["נעלו", "דלתות", "העזרה", "תקעו", "הריעו", "ותקעו"]) ∧
    (g ≤ 3 → (completedSounds 3 - completedSounds g = 2 * completedSounds 1 ↔ g = 1)) := by
  refine ⟨by decide, ?_⟩
  unfold completedSounds
  omega

end Talmud.TheIndependentBurningDispute
