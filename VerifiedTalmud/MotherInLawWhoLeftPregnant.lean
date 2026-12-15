import VerifiedTalmud.Catalog
/-! 119a:1–2. The first flag marks that her rival wife may be pregnant, the second that witnesses reported the husband’s death; until she knows, she may need levirate marriage or be freed from it by a child. The first flag marks that her mother-in-law left pregnant, the second that the ruling follows Rabbi Yehoshua; the first Tanna is concerned in that case, and Rabbi Yehoshua says she need not be. -/
namespace Talmud.MotherInLawWhoLeftPregnant
open Catalog

def paragraph1 : List String := ["מתני׳", "האשה", "שהלך", "בעלה", "וצרתה", "למדינת", "הים", "ובאו", "ואמרו", "לה", "מת", "בעליך", "לא", "תנשא", "ולא", "תתייבם", "עד", "שתדע", "שמא", "מעוברת", "היא", "צרתה"]
def paragraph2 : List String := ["היתה", "לה", "חמות", "אינה", "חוששת", "יצתה", "מליאה", "חוששת", "רבי", "יהושע", "אומר", "אינה", "חוששת:"]

def words : List String := paragraph1 ++ paragraph2
abbrev waitsForRival (rivalMayBePregnant witnessesSaidDead : Bool) := rivalMayBePregnant && witnessesSaidDead
abbrev mustBeConcerned (motherInLawLeftPregnant followsYehoshua : Bool) := motherInLawLeftPregnant && !followsYehoshua

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 30).take 3 = ["רבי", "יהושע", "אומר"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 12).take 10 = ["לא", "תנשא", "ולא", "תתייבם", "עד", "שתדע", "שמא", "מעוברת", "היא", "צרתה"]) ∧
    (waitsForRival p true = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 27).take 3 = ["יצתה", "מליאה", "חוששת"]) ∧
    (mustBeConcerned true y = !y) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.MotherInLawWhoLeftPregnant
