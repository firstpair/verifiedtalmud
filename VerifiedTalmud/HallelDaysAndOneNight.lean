import VerifiedTalmud.Catalog
/-! 4:5:2. The annual list distinguishes daytime readings and a separate night reading. -/
namespace Talmud.HallelDaysAndOneNight
open Catalog

def words : List String := ["הלכה:", "תַּנֵּי.", "שְׂמוֹנָה", "עָשָׂר", "יוֹם", "וְלַיְלָה", "אֶחָד", "קוֹרִין", "בָּהֶן", "אֶת", "הַהַלֵּל", "בְּכָל", "שָׁנָה.", "שְׂמוֹנַת", "יְמֵי", "הֶחָג", "וּשְׂמוֹנַת", "יְמֵי", "הַחֲנוּכָּה", "וְיוֹם", "טוֹב", "שֶׁלְעֲצֶרֶת", "וְיוֹם", "טוֹב", "הָרִאשׁוֹן", "שֶׁלְפֶּסַח", "וְלֵיְלוֹ."]

def yearly (festival lights weeks passover : Nat) := festival = 8 ∧ lights = 8 ∧ weeks = 1 ∧ passover = 1

theorem annualDays (a b c d : Nat) :
    ((words.drop 13).take 14 = ["שְׂמוֹנַת", "יְמֵי", "הֶחָג", "וּשְׂמוֹנַת", "יְמֵי", "הַחֲנוּכָּה", "וְיוֹם", "טוֹב", "שֶׁלְעֲצֶרֶת", "וְיוֹם", "טוֹב", "הָרִאשׁוֹן", "שֶׁלְפֶּסַח", "וְלֵיְלוֹ."]) ∧
    (yearly a b c d → a+b+c+d = 18) := by
  refine ⟨by decide, ?_⟩
  unfold yearly
  omega

theorem includingNight (a b c d : Nat) :
    ((words.drop 2).take 5 = ["שְׂמוֹנָה", "עָשָׂר", "יוֹם", "וְלַיְלָה", "אֶחָד"] ∧
     (words.drop 24).take 3 = ["הָרִאשׁוֹן", "שֶׁלְפֶּסַח", "וְלֵיְלוֹ."]) ∧
    (yearly a b c d → a+b+c+d+1 = 19 ∧ 18-(a+b) = 2) := by
  refine ⟨by decide, ?_⟩
  unfold yearly
  omega

end Talmud.HallelDaysAndOneNight
