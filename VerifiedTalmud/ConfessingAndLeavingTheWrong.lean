import VerifiedTalmud.Catalog
/-! 16a:15. Rav Adda bar Ahava’s comparison in the preceding paragraph leads to Proverbs 28:13. Model the paired condition for the promise, without claiming it is the only possible ground for mercy. Lamentations supplies the parallel of hands and heart. Even if the hands are lifted, a missing inward response defeats the conjunction. -/
namespace Talmud.ConfessingAndLeavingTheWrong
open Catalog

def words : List String := ["שנאמר", "(משלי", "כח,", "יג)", "ומודה", "ועוזב", "ירוחם", "ואומר", "(איכה", "ג,", "מא)", "נשא", "לבבינו", "אל", "כפים", "אל", "אל", "בשמים:"]

abbrev joined927 (outward inward : Prop) := outward ∧ inward

theorem textualCase (confess abandon : Prop) :
    ((words.drop 4).take 3 = ["ומודה", "ועוזב", "ירוחם"]) ∧
    (confess → (joined927 confess abandon ↔ abandon)) := by
  refine ⟨by decide, ?_⟩
  intro h
  exact ⟨And.right, fun ha => ⟨h,ha⟩⟩

theorem consequence (hands heart : Prop) :
    ((words.drop 11).take 4 = ["נשא", "לבבינו", "אל", "כפים"]) ∧
    (¬ heart → ¬ joined927 hands heart) := by
  refine ⟨by decide, ?_⟩
  exact fun h joined => h joined.2

end Talmud.ConfessingAndLeavingTheWrong
