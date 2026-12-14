import VerifiedTalmud.Catalog
/-! 59b:2–3. The written form speaks of a person putting water; the read form of water being put. The flag marks wetting that the owner welcomes. Wetting that merely happened is treated like wetting one does, so both need the owner’s approval. -/
namespace Talmud.WettingReadAsWilling
open Catalog

def paragraph2 : List String := ["שאני", "מחשבה", "דטומאה", "דכי", "מעשה", "דמי", "וכדרב", "פפא", "דרב", "פפא", "רמי", "כתיב", "(ויקרא", "יא,", "לח)", "כי", "יתן", "וקרינן", "כי", "יותן", "הא", "כיצד"]
def paragraph3 : List String := ["כי", "יותן", "דומיא", "דכי", "יתן", "מה", "יתן", "דניחא", "ליה", "אף", "יותן", "דניחא", "ליה"]

def words : List String := paragraph2 ++ paragraph3
abbrev susceptible (welcome : Bool) := welcome

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 8).take 2 = ["דרב", "פפא"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 11).take 1 = ["כתיב"] ∧
     (words.drop 15).take 5 = ["כי", "יתן", "וקרינן", "כי", "יותן"]) ∧
    (susceptible true = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 27).take 8 = ["מה", "יתן", "דניחא", "ליה", "אף", "יותן", "דניחא", "ליה"]) ∧
    (susceptible w = true ↔ w = true ∧ susceptible false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WettingReadAsWilling
