import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! Berakhot 39a:1–3. Model quantities in a common unit.
The standard is a medium olive. The olive served to Rabbi Yoḥanan
was larger. Discarding the pit may still leave the required amount. -/
namespace Talmud.OliveRemainder
open Catalog

def enough (p : Person) (whole pit medium : Nat) :=
  p = «rabbi-yochanan-b-napacha» ∧ 0 < medium ∧ medium ≤ whole-pit
def attribution3 : List String := ["דתנן", "זית", "שאמרו", "לא", "קטן", "ולא", "גדול", "אלא", "בינוני", "וזהו", "אגורי", "ואמר", "רבי", "אבהו", "לא", "אגורי", "שמו", "אלא", "אברוטי", "שמו", "ואמרי", "לה", "סמרוסי", "שמו", "ולמה", "נקרא", "שמו", "אגורי", "ששמנו", "אגור", "בתוכו"]
def attribution15 : List String := ["אמר", "ליה", "רבי", "ירמיה", "לרבי", "זירא", "רבי", "יוחנן", "היכי", "מברך", "על", "זית", "מליח", "כיון", "דשקילא", "לגרעיניה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((attribution3.drop 12).take 2 = ["רבי", "אבהו"]) else
  if p = «rabbi-yirmeyah» then decide ((attribution15.drop 2).take 2 = ["רבי", "ירמיה"]) else
  if p = «rav-zera» then decide ((attribution15.drop 4).take 2 = ["לרבי", "זירא"]) else
  false

theorem threshold (w pit m : Nat) (pos : 0 < m) : (participant «rabbi-yirmeyah» = true ∧
     participant «rav-zera» = true ∧
     participant «rabbi-abahu» = true) ∧
    (enough «rabbi-yochanan-b-napacha» w pit m ↔ m+pit ≤ w) := by
  refine ⟨by decide, ?_⟩
  simp [enough]
  omega
theorem strict (w pit m : Nat) (p : 0 < pit) (h : enough «rabbi-yochanan-b-napacha» w pit m) : (participant «rabbi-yirmeyah» = true ∧
     participant «rav-zera» = true) ∧
    (m < w) := by
  refine ⟨by decide, ?_⟩
  unfold enough at h
  omega
theorem largeAlone : (participant «rabbi-yirmeyah» = true ∧
     participant «rav-zera» = true) ∧
    (¬∀ w pit m, 0 < m → m < w → pit < w → enough «rabbi-yochanan-b-napacha» w pit m) := by
  refine ⟨by decide, ?_⟩
  intro h
  have := h 5 2 4 (by decide) (by decide) (by decide)
  unfold enough at this
  omega
theorem smallerPit (w a b m : Nat) (h : enough «rabbi-yochanan-b-napacha» w a m) (k : b ≤ a) :
    (participant «rabbi-yirmeyah» = true ∧
     participant «rav-zera» = true) ∧
    (enough «rabbi-yochanan-b-napacha» w b m) := by
  refine ⟨by decide, ?_⟩
  unfold enough at *
  exact ⟨rfl,by omega⟩

end Talmud.OliveRemainder
