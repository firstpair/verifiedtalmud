import VerifiedTalmud.Catalog
/-! 9a:12. The translators of the Torah of Moses for King Ptolemy are said to agree. Track the two candidate subjects using a simple first-position heuristic and hold the verb fixed. This models the suggested misreading only. Treat the placement of the opening noun and the number of the verb in the human creation passage as independent possible cues. Both risks described in the explanation disappear jointly only after both adjustments. -/
namespace Talmud.OpeningChangesForPtolemy
open Catalog

def words : List String := ["וכתבו", "לו", "אלהים", "ברא", "בראשית", "(בראשית", "א,", "א)", "אעשה", "אדם", "בצלם", "ובדמות", "(בראשית", "א,", "כו)"]
def context9ap11 : List String := ["ומשום", "מעשה", "דתלמי", "המלך", "דתניא", "מעשה", "בתלמי", "המלך", "שכינס", "שבעים", "ושנים", "זקנים", "והכניסן", "בשבעים", "ושנים", "בתים", "ולא", "גילה", "להם", "על", "מה", "כינסן", "ונכנס", "אצל", "כל", "אחד", "ואחד", "ואמר", "להם", "כתבו", "לי", "תורת", "משה", "רבכם", "נתן", "הקב\"ה", "בלב", "כל", "אחד", "ואחד", "עצה", "והסכימו", "כולן", "לדעת", "אחת"]


inductive Token where
  | beginning | creator | creates
  deriving DecidableEq
def opening (frontCreator : Bool) : List Token :=
  if frontCreator then [.creator,.creates,.beginning] else [.beginning,.creates,.creator]
def readings (frontCreator singular : Bool) :=
  ((opening frontCreator).head? == some .beginning, !singular)

def inPassage (p : Person) : Bool :=
  if p = «king-ptolemy» then decide ((context9ap11.drop 5).take 3 = ["מעשה", "בתלמי", "המלך"]) else
  if p = «moses» then decide ((context9ap11.drop 31).take 3 = ["תורת", "משה", "רבכם"]) else
  false

theorem ordering (f : Bool) :
    (inPassage «king-ptolemy» = true ∧
     inPassage «moses» = true ∧
     (context9ap11.drop 41).take 4 = ["והסכימו", "כולן", "לדעת", "אחת"] ∧
     (words.drop 0).take 5 = ["וכתבו", "לו", "אלהים", "ברא", "בראשית"]) ∧
    ((opening f)[1]? = some .creates ∧ ((opening f).head? = some .creator ↔ f = true)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem twoChanges (o s : Bool) :
    (inPassage «king-ptolemy» = true ∧
     inPassage «moses» = true ∧
     (words.drop 8).take 4 = ["אעשה", "אדם", "בצלם", "ובדמות"]) ∧
    (readings o s = (false,false) ↔ o = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases s <;> decide

end Talmud.OpeningChangesForPtolemy
