import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 60a:2-3. Rabbi Yehoshua ben Ḥananya’s reply follows two preparations of six months each, one in summer and one in winter.
MODEL: Model the narrative’s two successive periods without overlap. No identification of the unnamed emperor.
-/
namespace Talmud.ImperialFeasts
open Catalog

def test (v : Person) (start summer winter : Nat) := v=«rabbi-yehoshua-b-hananyah» ∧ summer=start+6 ∧ winter=summer+6

def attribution2 : List String := ["אמר", "ליה", "קיסר", "לרבי", "יהושע", "בן", "חנניה", "בעינא", "דאיצבית", "ליה", "נהמא", "לאלהיכו", "אמר", "ליה", "לא", "מצית", "אמאי", "נפישי", "חילוותיה", "א\"ל", "איברא", "אמר", "ליה", "פוק", "צבית", "לגידא", "דרביתא", "דרויחא", "עלמא", "טרח", "שיתא", "ירחי", "קייטא", "אתא", "זיקא", "כנשיה", "לימא"]

def participant (p : Person) : Bool :=
  if p = «caesar1» then decide ((attribution2.drop 2).take 1 = ["קיסר"]) else
  false

theorem span (s u w : Nat) (h : test «rabbi-yehoshua-b-hananyah» s u w) :
    (participant «caesar1» = true) ∧
    (w=s+12 ∧ 2*u=s+w) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

theorem reconstruct (s w : Nat) :
    (participant «caesar1» = true) ∧
    ((∃ u, test «rabbi-yehoshua-b-hananyah» s u w) ↔ w=s+12) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨u,h⟩; simp [test] at h; omega
  · intro h; exact ⟨s+6,by simp [test]; omega⟩

end Talmud.ImperialFeasts
