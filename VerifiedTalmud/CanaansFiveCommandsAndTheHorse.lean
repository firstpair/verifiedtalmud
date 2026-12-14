import VerifiedTalmud.Catalog
/-! 113b:12–13. Love one another, love robbery, love lewdness, hate your masters, do not speak truth: one each. Six are listed; some add that it seeks to kill its rider in battle. -/
namespace Talmud.CanaansFiveCommandsAndTheHorse
open Catalog

def paragraph12 : List String := ["חמשה", "דברים", "צוה", "כנען", "את", "בניו", "אהבו", "זה", "את", "זה", "ואהבו", "את", "הגזל", "ואהבו", "את", "הזמה", "ושנאו", "את", "אדוניכם", "ואל", "תדברו", "אמת"]
def paragraph13 : List String := ["ששה", "דברים", "נאמרים", "בסוס", "אוהב", "את", "הזנות", "ואוהב", "את", "המלחמה", "ורוחו", "גסה", "ומואס", "את", "השינה", "ואוכל", "הרבה", "ומוציא", "קמעה", "וי\"א", "אף", "מבקש", "להרוג", "בעליו", "במלחמה"]

def words : List String := paragraph12 ++ paragraph13
abbrev commandCount (love robbery lewdness hate lies : Nat) : Nat := love + robbery + lewdness + hate + lies
abbrev horseTraits (listed someSay : Nat) : Nat := listed + someSay

def inPassage (p : Person) : Bool :=
  if p = «canaan» then decide ((words.drop 2).take 2 = ["צוה", "כנען"]) else
  false

theorem textualCase (a : Nat) :
    (inPassage «canaan» = true ∧
     (words.drop 0).take 6 = ["חמשה", "דברים", "צוה", "כנען", "את", "בניו"]) ∧
    (a = 1 → commandCount a 1 1 1 1 = 5) := by
  refine ⟨by decide, ?_⟩
  unfold commandCount
  omega

theorem consequence (l : Nat) :
    (inPassage «canaan» = true ∧
     (words.drop 22).take 4 = ["ששה", "דברים", "נאמרים", "בסוס"]) ∧
    (l = 6 → horseTraits l 1 = 7) := by
  refine ⟨by decide, ?_⟩
  unfold horseTraits
  omega

end Talmud.CanaansFiveCommandsAndTheHorse
