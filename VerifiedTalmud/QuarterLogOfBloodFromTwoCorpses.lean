import VerifiedTalmud.Catalog
/-! 52b:5–6. Rabbi told Bar Kappara not to list it among the retractions, since Rabbi Akiva’s teaching stood: a quarter-log gathered from two corpses imparts impurity. The plural “bodies” teaches that two corpses combine. The flag takes Rabbi Akiva’s view; a quarter-log from one corpse is impure on every view. -/
namespace Talmud.QuarterLogOfBloodFromTwoCorpses
open Catalog

def paragraph5 : List String := ["ואיבעית", "אימא", "כי", "קתני", "כל", "היכא", "דהדר", "ביה", "לאפוקי", "רביעית", "דם", "דלא", "הדר", "ביה", "דאמר", "ליה", "רבי", "לבר", "קפרא", "לא", "תשנה", "רביעית", "דם", "בחזרה", "שהרי", "למודו", "של", "ר'", "עקיבא", "בידו"]
def paragraph6 : List String := ["ועוד", "המקרא", "מסייעו", "ועל", "כל", "נפשות", "מת", "לא", "יבא", "ר\"ש", "אומר", "עד", "ימיו", "היה", "מטמא", "אם", "משמת", "חזר", "בו", "איני", "יודע", "תנא", "הושחרו", "שיניו", "מפני", "תעניותיו"]

def words : List String := paragraph5 ++ paragraph6
abbrev impure (quarterLogs corpses : Nat) (akivaView : Bool) : Bool := 1 ≤ quarterLogs && (corpses ≤ 1 || akivaView)

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 16).take 1 = ["רבי"]) else
  if p = «bar-kappara» then decide ((words.drop 17).take 2 = ["לבר", "קפרא"]) else
  if p = «rabbi-akiva» then decide ((words.drop 27).take 2 = ["ר'", "עקיבא"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     inPassage «bar-kappara» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 19).take 5 = ["לא", "תשנה", "רביעית", "דם", "בחזרה"]) ∧
    (impure 1 2 true = true ∧ impure 0 1 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «bar-kappara» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 33).take 6 = ["ועל", "כל", "נפשות", "מת", "לא", "יבא"]) ∧
    (impure 1 2 a = a ∧ impure 1 1 a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.QuarterLogOfBloodFromTwoCorpses
