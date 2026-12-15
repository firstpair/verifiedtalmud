import VerifiedTalmud.Catalog
/-! 8b:1–2. The flags mark that the ruling is Rabbi Eliezer’s and that Rabbi Ḥanina ben Gamliel holds the same view. The Gemara says the ruling rests on the concurrence of both. Five prayers (evening, morning, additional, afternoon and ne’ila) each have seven blessings followed by confession: thirty-five. -/
namespace Talmud.SevenBlessingsAndConfessionOnYomKippur
open Catalog

def paragraph1 : List String := ["והא", "קשיש", "מיניה", "טובא", "אלא", "משום", "דקאי", "רבי", "חנינא", "בן", "גמליאל", "בשיטתיה"]
def paragraph2 : List String := ["ומי", "קאי", "והתניא", "אור", "יוה\"כ", "מתפלל", "שבע", "ומתודה", "שחרית", "מתפלל", "שבע", "ומתודה", "מוסף", "מתפלל", "שבע", "ומתודה", "מנחה", "מתפלל", "שבע", "ומתודה", "בנעילה", "מתפלל", "שבע", "ומתודה", "בערבית", "מתפלל", "שבע", "מעין", "שמנה", "עשרה"]

def words : List String := paragraph1 ++ paragraph2
abbrev halakhaLikeEliezer (eliezerView haninaConcurs : Bool) : Bool := eliezerView && haninaConcurs
abbrev blessingsWithConfession (prayers perPrayer : Nat) : Nat := prayers * perPrayer

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-gamliel» then decide ((words.drop 8).take 3 = ["חנינא", "בן", "גמליאל"]) else
  false

theorem textualCase (e h : Bool) :
    (inPassage «rabbi-hanina-b-gamliel» = true ∧
     (words.drop 6).take 6 = ["דקאי", "רבי", "חנינא", "בן", "גמליאל", "בשיטתיה"]) ∧
    (halakhaLikeEliezer e h = true ↔ e = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases h <;> decide

theorem consequence (p k : Nat) :
    (inPassage «rabbi-hanina-b-gamliel» = true ∧
     (words.drop 32).take 4 = ["בנעילה", "מתפלל", "שבע", "ומתודה"]) ∧
    (p = 5 → k = 7 → blessingsWithConfession p k = 35) := by
  refine ⟨by decide, ?_⟩
  intro hp hk
  subst hp
  subst hk
  rfl

end Talmud.SevenBlessingsAndConfessionOnYomKippur
