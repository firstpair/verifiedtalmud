import VerifiedTalmud.Catalog
/-! 1:3:5. The mishna permits reading from the eleventh to the fifteenth of Adar. The bare name Rebbi is Rebbi Judah the Prince. The fourteenth, the ordinary day of Purim, lies within the range. -/
namespace Talmud.ReadingFromTheEleventh
open Catalog

def words : List String := ["אָמַר", "רִבִּי.", "סָלְקָת", "מַתְנִיתָה", "אַחַד", "עָשָׂר", "וּשְׁנֵים", "עָשָׂר", "וּשְׁלֹשָׁה", "עָשָׂר", "וְאַרְבָּעָה", "עָשָׂר", "וַחֲמִשָּׁה", "עָשָׂר."]

abbrev daysFrom (first last : Nat) : Nat := last + 1 - first

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 2 = ["אָמַר", "רִבִּי."]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabi» = true ∧
     (words.drop 4).take 6 = ["אַחַד", "עָשָׂר", "וּשְׁנֵים", "עָשָׂר", "וּשְׁלֹשָׁה", "עָשָׂר"]) ∧
    (a = 11 → b = 15 → daysFrom a b = 5) := by
  refine ⟨by decide, ?_⟩
  unfold daysFrom
  omega

theorem consequence (d : Nat) :
    (inPassage «rabi» = true ∧
     (words.drop 10).take 4 = ["וְאַרְבָּעָה", "עָשָׂר", "וַחֲמִשָּׁה", "עָשָׂר."]) ∧
    (d = 14 → 11 ≤ d ∧ d ≤ 15) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ReadingFromTheEleventh
