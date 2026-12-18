import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.OnePetition
open Catalog
set_option autoImplicit false

def landscape (p : Person) (food alive : Prop) :=
  p = «rabbi-shmuel-b-nahmani» ∧ (food → alive)

def attribution8 : List String := ["ומנלן", "דלא", "מצלינן", "אתרתי", "דכתיב", "(עזרא", "ח,", "כג)", "ונצומה", "ונבקשה", "מאלהינו", "על", "זאת", "מכלל", "דאיכא", "אחריתי", "במערבא", "אמרי", "משמיה", "דר'", "חגי", "מהכא", "(דניאל", "ב,", "יח)", "ורחמין", "למבעא", "מן", "קדם", "אלה", "שמיא", "על", "רזא", "דנא", "מכלל", "דאיכא", "אחריתי"]

def participant (p : Person) : Bool :=
  if p = «ezra» then decide ((attribution8.drop 5).take 3 = ["(עזרא", "ח,", "כג)"]) else
  if p = «rabbi-haggai» then decide ((attribution8.drop 20).take 1 = ["חגי"]) else
  if p = «daniel» then decide ((attribution8.drop 22).take 3 = ["(דניאל", "ב,", "יח)"]) else
  false

theorem one (f a : Prop) (h : landscape «rabbi-shmuel-b-nahmani» f a) :
    (participant «ezra» = true ∧
     participant «rabbi-haggai» = true ∧
     participant «daniel» = true) ∧
    (f ↔ f ∧ a) := by
  refine ⟨by decide, ?_⟩
  unfold landscape at *
  grind

theorem noReverse : (participant «ezra» = true ∧
     participant «rabbi-haggai» = true ∧
     participant «daniel» = true) ∧
    (∃ f a : Prop, landscape «rabbi-shmuel-b-nahmani» f a ∧ a ∧ ¬f) := by
  refine ⟨by decide, ?_⟩
  exact ⟨False,True,by simp [landscape]⟩

end Talmud.OnePetition
