import VerifiedTalmud.Catalog
/-! 9b:9–11. The flags mark the sin offering brought, the guilt offering brought, and the view of Rabbi Yehuda (bar Il’ai). The first tanna waits for the sin offering, Rabbi Yehuda for the guilt offering. “The law of the leper” teaches one law for several lepers: any number of afflictions above zero calls for one set of offerings. -/
namespace Talmud.OneLawForManyLepers
open Catalog

def paragraph9 : List String := ["הביא", "ציפרין", "ונתנגע", "לא", "עלו", "לו", "עד", "שיביא", "חטאתו", "רבי", "יהודה", "אומר", "עד", "שיביא", "אשמו:"]
def paragraph10 : List String := ["גמ׳", "מנלן", "דכתיב", "(במדבר", "ה,", "כט)", "זאת", "תורת", "הקנאות", "תורה", "אחת", "לקנויין", "הרבה:"]
def paragraph11 : List String := ["מצורע", "שנתנגע", "נגעים", "הרבה", "כו':", "מנלן", "דכתיב", "(ויקרא", "יד,", "לב)", "זאת", "תורת", "המצורע", "תורה", "אחת", "למצורעים", "הרבה:"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev birdsCount (broughtSin broughtGuilt yehudaView : Bool) := if yehudaView then broughtGuilt else broughtSin
abbrev sets (afflictions : Nat) : Nat := if afflictions = 0 then 0 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 9).take 5 = ["רבי", "יהודה", "אומר", "עד", "שיביא"]) else
  false

theorem textualCase (s g y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 6 = ["לא", "עלו", "לו", "עד", "שיביא", "חטאתו"]) ∧
    (birdsCount s g true = g ∧ birdsCount s g false = s ∧ birdsCount true true y = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases g <;> cases y <;> decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 41).take 3 = ["תורה", "אחת", "למצורעים"]) ∧
    (sets (n + 1) = 1 ∧ sets 0 = 0) := by
  refine ⟨by decide, ?_⟩
  simp [sets]

end Talmud.OneLawForManyLepers
