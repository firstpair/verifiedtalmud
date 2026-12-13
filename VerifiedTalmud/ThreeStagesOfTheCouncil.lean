import VerifiedTalmud.Catalog
/-! 1:2:4. Using Rabbi Yehoshua ben Levi’s numbers as lower bounds, fifteen attendances suffice across all three stages only at the stated sizes. If three start and everyone stays, adding exactly four people in total reaches all three thresholds precisely when at least two join before deliberation. -/
namespace Talmud.ThreeStagesOfTheCouncil
open Catalog

def words : List String := ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "שָׁמַע", "כּוּלְּהוֹן", "מֵהָדָא.", "וַיִּקַּח", "רַב", "טַבָּחִים", "אֶת", "שְׁלֹשֶׁת", "שׁוֹמְרֵי", "הַסַּף.", "מִיכָּן", "שֶׁמַּתְחִילִין", "בִּשְׁלֹשָׁה.", "וַחֲמִשָּׁה", "אֲנָשִׁים", "מֵרוֹאֵי", "פְנֵי", "הַמֶּלֶךְ.", "מִיכָּן", "שֶׁנּוֹשְׂאִין", "וְנוֹתְנִין", "בַּחֲמִשָּׁה.", "וְשִׁבְעָה", "אֲנָשִׁים", "מֵרוֹאֵי", "פְנֵי", "הַמֶּלֶךְ.", "מִיכָּן", "שֶׁגּוֹמְרִין", "בְּשִׁבְעָה."]

def stages (a b c : Nat) := 3 ≤ a ∧ 5 ≤ b ∧ 7 ≤ c

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 0).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 14).take 3 = ["מִיכָּן", "שֶׁמַּתְחִילִין", "בִּשְׁלֹשָׁה."] ∧
     (words.drop 22).take 4 = ["מִיכָּן", "שֶׁנּוֹשְׂאִין", "וְנוֹתְנִין", "בַּחֲמִשָּׁה."] ∧
     (words.drop 31).take 3 = ["מִיכָּן", "שֶׁגּוֹמְרִין", "בְּשִׁבְעָה."]) ∧
    (stages a b c → a + b + c ≤ 15 → a = 3 ∧ b = 5 ∧ c = 7) := by
  refine ⟨by decide, ?_⟩
  unfold stages
  omega

theorem consequence (x y : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 22).take 4 = ["מִיכָּן", "שֶׁנּוֹשְׂאִין", "וְנוֹתְנִין", "בַּחֲמִשָּׁה."] ∧
     (words.drop 31).take 3 = ["מִיכָּן", "שֶׁגּוֹמְרִין", "בְּשִׁבְעָה."]) ∧
    (x+y = 4 → (stages 3 (3+x) (3+x+y) ↔ 2 ≤ x)) := by
  refine ⟨by decide, ?_⟩
  unfold stages
  omega

end Talmud.ThreeStagesOfTheCouncil
