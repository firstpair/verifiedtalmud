import VerifiedTalmud.Catalog
/-! 9:9:1. Consider an interval containing one Sabbatical year. A full cycle counts it while a term of seven counted years skips it. The price stays fixed at seven hundred. Generalize just the counting operation. For a positive contractual target the elapsed calendar must reach the target plus the excluded years. No claim is made about their placement. -/
namespace Talmud.ASevenYearTermOrACycle
open Catalog

def words : List String := ["משנה:", "הַמְקַבֵּל", "שָׂדֶה", "מֵחֲבֵירוֹ", "לְשָׁבוּעַ", "אֶחָד", "בִּשְׁבַע", "מֵאוֹת", "זוּז", "הַשְּׁבִיעִית", "מִן", "הַמִּנְיָין.", "קִיבְּלָהּ", "מִמֶּנּוּ", "שֶׁבַע", "שָׁנִים", "בִּשְׁבַע", "מֵאוֹת", "זוּז", "אֵין", "הַשְּׁבִיעִית", "מִן", "הַמִּנְיָין."]


def credited (cycle : Bool) (calendar restYears : Nat) :=
  if cycle then calendar else calendar - restYears

theorem sevenAtSevenHundred (d : Nat) :
    ((words.drop 4).take 8 = ["לְשָׁבוּעַ", "אֶחָד", "בִּשְׁבַע", "מֵאוֹת", "זוּז", "הַשְּׁבִיעִית", "מִן", "הַמִּנְיָין."] ∧
     (words.drop 14).take 9 = ["שֶׁבַע", "שָׁנִים", "בִּשְׁבַע", "מֵאוֹת", "זוּז", "אֵין", "הַשְּׁבִיעִית", "מִן", "הַמִּנְיָין."]) ∧
    ((7 ≤ credited true d 1 ∧ credited false d 1 < 7) ↔ d = 7) := by
  refine ⟨by decide, ?_⟩
  simp [credited] <;> omega

theorem elapsedTime (n d y : Nat) :
    ((words.drop 19).take 4 = ["אֵין", "הַשְּׁבִיעִית", "מִן", "הַמִּנְיָין."]) ∧
    (0 < n → (n ≤ credited false d y ↔ n+y ≤ d)) := by
  refine ⟨by decide, ?_⟩
  simp [credited] <;> omega

end Talmud.ASevenYearTermOrACycle
