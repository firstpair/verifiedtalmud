import VerifiedTalmud.Catalog
/-! 54b:2–4. A saddlecloth not tied on, a bell even if plugged, a ladder around its neck, and a strap on its leg: four. The flags mark a strap between its horns and going out on Shabbat. Together they match what the mishna forbids for a cow. -/
namespace Talmud.ElazarBenAzaryasCowStrap
open Catalog

def paragraph2 : List String := ["מתני׳", "אין", "חמור", "יוצא", "במרדעת", "בזמן", "שאינה", "קשורה", "לו", "ולא", "בזוג", "אף", "על", "פי", "שהוא", "פקוק", "ולא", "בסולם", "שבצוארו", "ולא", "ברצועה", "שברגלו"]
def paragraph3 : List String := ["ואין", "התרנגולים", "יוצאין", "בחוטין", "ולא", "ברצועה", "שברגליהם", "ואין", "הזכרים", "יוצאין", "בעגלה", "שתחת", "האליה", "שלהן"]
def paragraph4 : List String := ["ואין", "הרחלים", "יוצאות", "חנונות", "ואין", "העגל", "יוצא", "בגימון", "ולא", "פרה", "בעור", "הקופר", "ולא", "ברצועה", "שבין", "קרניה", "פרתו", "של", "רבי", "אלעזר", "בן", "עזריה", "היתה", "יוצאה", "ברצועה", "שבין", "קרניה", "שלא", "ברצון", "חכמים:"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev donkeyItems (cloth bell ladder strap : Nat) : Nat := cloth + bell + ladder + strap
abbrev againstSages (strapBetweenHorns onShabbat : Bool) : Bool := strapBetweenHorns && onShabbat

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 55).take 3 = ["אלעזר", "בן", "עזריה"]) else
  false

theorem textualCase (a b c d : Nat) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 1).take 4 = ["אין", "חמור", "יוצא", "במרדעת"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → donkeyItems a b c d = 4) := by
  refine ⟨by decide, ?_⟩
  unfold donkeyItems
  omega

theorem consequence (s b : Bool) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 52).take 6 = ["פרתו", "של", "רבי", "אלעזר", "בן", "עזריה"]) ∧
    (againstSages s b = true ↔ s = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

end Talmud.ElazarBenAzaryasCowStrap
