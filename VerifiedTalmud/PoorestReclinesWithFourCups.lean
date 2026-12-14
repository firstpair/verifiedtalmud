import VerifiedTalmud.Catalog
/-! 10:1:1. The flags mark the time close to the afternoon offering and that it has become dark. Then he waits until dark. The flag marks a poor man supported from the charity plate; the number counts cups. Not fewer than four, even for him. -/
namespace Talmud.PoorestReclinesWithFourCups
open Catalog

def words : List String := ["משנה:", "עֶרֶב", "פְּסָחִים", "סָמוּךְ", "לַמִּנְחָה", "לֹא", "יֹאכַל", "אָדָם", "עַד", "שֶׁתֶּחְשַׁךְ.", "וַאֲפִילוּ", "עָנִי", "שֶׁבְּיִשְׂרָאֵל", "לֹא", "יֹאכַל", "עַד", "שֶׁיָּסֵב.", "וְלֹא", "יִפְחֲתוּ", "לוֹ", "מֵאַרְבָּעָה", "כוֹסוֹת", "שֶׁל", "יַיִן", "וַאֲפִילוּ", "מִן", "הַתַּמְחוּי:"]

abbrev mayEat (nearMincha dark : Bool) : Bool := !nearMincha || dark
abbrev enoughCups (cups : Nat) (poor : Bool) : Bool := decide (4 ≤ cups)

theorem textualCase (d : Bool) :
    ((words.drop 5).take 4 = ["לֹא", "יֹאכַל", "אָדָם", "עַד"]) ∧
    (mayEat true false = false ∧ mayEat true true = true ∧ mayEat false d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (p : Bool) :
    ((words.drop 17).take 7 = ["וְלֹא", "יִפְחֲתוּ", "לוֹ", "מֵאַרְבָּעָה", "כוֹסוֹת", "שֶׁל", "יַיִן"]) ∧
    (enoughCups 4 p = true ∧ enoughCups 3 p = false ∧ enoughCups 5 p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PoorestReclinesWithFourCups
