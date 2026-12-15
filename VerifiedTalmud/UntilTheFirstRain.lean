import VerifiedTalmud.Catalog
/-! 9:5:3. Until one rain has fallen. The number of rains fallen is the variable; none does not end the term, one or more does. The first flag says the term was set until the rain, the second that a rain fell. Rebbi Zeïra is rav-zera, whose Jerusalem Talmud spelling זעירא is a catalog alias. -/
namespace Talmud.UntilTheFirstRain
open Catalog

def words : List String := ["רִבִּי", "זְעִירָא", "בָּעֵי", "אָמַר", "עַד", "הַגֶּשֶׁם", "עַד", "שֶׁיֵּרֵד", "הַגֶּשֶׁם", "אֶחָד."]

abbrev untilFirstRain (n : Nat) : Prop := 1 ≤ n
abbrev endsAt (saidUntilRain rainFell : Bool) : Bool := saidUntilRain && rainFell

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 3 = ["רִבִּי", "זְעִירָא", "בָּעֵי"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-zera» = true ∧
     (words.drop 6).take 4 = ["עַד", "שֶׁיֵּרֵד", "הַגֶּשֶׁם", "אֶחָד."]) ∧
    (untilFirstRain (n + 1) ∧ ¬ untilFirstRain 0) := by
  refine ⟨by decide, ?_⟩
  unfold untilFirstRain
  omega

theorem consequence (s : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 3).take 3 = ["אָמַר", "עַד", "הַגֶּשֶׁם"]) ∧
    (endsAt true true = true ∧ endsAt s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.UntilTheFirstRain
