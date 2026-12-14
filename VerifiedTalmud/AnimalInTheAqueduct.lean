import VerifiedTalmud.Catalog
/-! 128b:4–7. The first flag marks an animal that fell in and the second that it can be fed where it is. Rav Yehuda’s ruling in the name of Rav applies only where feeding in place is impossible. The first flag marks the Torah prohibition of causing animals suffering and the second the rabbinic rule against negating a vessel’s readiness. The Torah rule overrides the rabbinic one. -/
namespace Talmud.AnimalInTheAqueduct
open Catalog

def paragraph4 : List String := ["גמ׳", "אמר", "רב", "יהודה", "אמר", "רב", "בהמה", "שנפלה", "לאמת", "המים", "מביא", "כרים", "וכסתות", "ומניח", "תחתיה", "ואם", "עלתה", "עלתה"]
def paragraph5 : List String := ["מיתיבי", "בהמה", "שנפלה", "לאמת", "המים", "עושה", "לה", "פרנסה", "במקומה", "בשביל", "שלא", "תמות", "פרנסה", "אין", "כרים", "וכסתות", "לא"]
def paragraph6 : List String := ["לא", "קשיא", "הא", "דאפשר", "בפרנסה", "הא", "דאי", "אפשר", "בפרנסה", "אפשר", "בפרנסה", "אין", "ואי", "לא", "מביא", "כרים", "וכסתות", "ומניח", "תחתיה"]
def paragraph7 : List String := ["והא", "קא", "מבטל", "כלי", "מהיכנו", "סבר", "מבטל", "כלי", "מהיכנו", "דרבנן", "צער", "בעלי", "חיים", "דאורייתא", "ואתי", "דאורייתא", "ודחי", "דרבנן:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev bringsCushions (fell canFeed : Bool) := fell && !canFeed
abbrev overrides (torahSuffering rabbinicMuktzeh : Bool) := torahSuffering && rabbinicMuktzeh

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 1).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (f c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 37).take 7 = ["הא", "דאפשר", "בפרנסה", "הא", "דאי", "אפשר", "בפרנסה"]) ∧
    (bringsCushions f c = true ↔ f = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases c <;> decide

theorem consequence (t r : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 64).take 8 = ["צער", "בעלי", "חיים", "דאורייתא", "ואתי", "דאורייתא", "ודחי", "דרבנן:"]) ∧
    (overrides t r = true ↔ t = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases r <;> decide

end Talmud.AnimalInTheAqueduct
