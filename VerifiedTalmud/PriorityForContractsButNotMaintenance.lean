import VerifiedTalmud.Catalog
/-! 10:1:1–2. Assume two equal contract claims, each at least as large as the fund. The earlier rank passes to the corresponding heirs. Use a positive even fund and equal needs to illustrate the stated equality without rounding. -/
namespace Talmud.PriorityForContractsButNotMaintenance
open Catalog

def paragraph1 : List String := ["משנה:", "מִי", "שֶׁהָיָה", "נָשׂוּי", "שְׁתֵּי", "נָשִׁים", "וָמֵת", "הָרִאשׁוֹנָה", "קוֹדֶמֶת", "לַשְּׁנִיָיה.", "יוֹרְשֵׁי", "הָרִאשׁוֹנָה", "קוֹדְמִין", "לְיוֹרְשֵׁי", "הַשְּׁנִיָיה.", "נָשָׂא", "אֶת", "הָרִאשׁוֹנָה", "וָמֵתָה", "נָשָׂה", "אֶת", "הַשְּׁנִיָיה", "וּמֵת", "הוּא.", "שְׁנִיָיה", "וְיוֹרְשֶׁיהָ", "קוֹדְמִין", "לְיוֹרְשֵׁי", "הָרִאשׁוֹנָה."]
def paragraph2 : List String := ["הלכה:", "מִי", "שֶׁהָיָה", "נָשׂוּי", "שְׁתֵּי", "נָשִׁים", "כול׳.", "מַתְנִיתָא", "לְעִנְיָין", "כְּתוּבָּה.", "אֲבָל", "לְעִנְיָין", "מְזוֹנוֹת", "שְׁתֵיהֶן", "שָׁווֹת.", "כְּתוּבָּה", "וּקְבוּרָה", "מִי", "קוֹדֵם.", "כְּתוּבָּה", "וּמִלְוָה", "בְעֵדִים", "מִי", "קוֹדֵם.", "כְּתוּבָּה", "וּפַרְנָסַת", "בָּנוֹת", "מִי", "קוֹדֵם.", "מָאן", "דְּאָמַר.", "גּוֹבִין", "פָּרנָסָה", "מִן", "מְשׁוּעְבָּדִין.", "פַּרְנָסַת", "בָּנוֹת", "קוֹדֶמֶת.", "וּמָאן", "דָּמַר.", "אֵין", "גּוֹבִין", "פָּרנָסָה", "מִן", "מְשׁוּעְבָּדִין.", "אֵין", "פַּרְנָסַת", "בָּנוֹת", "קוֹדֶמֶת."]

def words : List String := paragraph1 ++ paragraph2
inductive Claim where | contract | maintenance deriving DecidableEq
open Claim
abbrev earlierWins (c : Claim) := c = contract
abbrev shares (c : Claim) (available : Nat) := if earlierWins c then (available,0) else (available/2,available/2)

theorem textualCase (n : Nat) :
    ((words.drop 7).take 3 = ["הָרִאשׁוֹנָה", "קוֹדֶמֶת", "לַשְּׁנִיָיה."] ∧
     (words.drop 10).take 5 = ["יוֹרְשֵׁי", "הָרִאשׁוֹנָה", "קוֹדְמִין", "לְיוֹרְשֵׁי", "הַשְּׁנִיָיה."]) ∧
    (shares contract n = (n,0)) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (n : Nat) :
    ((words.drop 36).take 8 = ["מַתְנִיתָא", "לְעִנְיָין", "כְּתוּבָּה.", "אֲבָל", "לְעִנְיָין", "מְזוֹנוֹת", "שְׁתֵיהֶן", "שָׁווֹת."]) ∧
    (shares maintenance (2*(n+1)) = (n+1,n+1) ∧ shares maintenance (2*(n+1)) ≠ shares contract (2*(n+1))) := by
  refine ⟨by decide, ?_⟩
  simp [shares,earlierWins]

end Talmud.PriorityForContractsButNotMaintenance
