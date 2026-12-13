import VerifiedTalmud.Catalog
/-! 7:1:12. Numbering the three festivals in order from Purim, only oil has a later deadline once Passover has passed. In this three-stage calendar, the only stage still before the deadline for oil but past the cutoff for wine is the interval just after Passover. -/
namespace Talmud.WineOilAndDriedFigs
open Catalog

def words : List String := ["וְהָדָא", "קְנִיבְתָא", "דְיַרְקָא", "מַסְקִין", "לָהּ", "לְאִיגְרָא", "וְהִיא", "יָבְשָׁה", "מִן", "גַּרְמָהּ.", "רִבִּי", "יוֹחָנָן", "בְּשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹצָדָק", "בְּיַיִן", "עַד", "הַפֶּסַח", "בְּשֶׁמֶן", "עַד", "הָעֲצֶרֶת", "וּבְגְּרוֹגְרוֹת", "עַד", "הַפּוּרִים.", "רִבִּי", "בֵּיבַי", "בְשֵׁם", "רִבִּי", "חֲנִינָה", "וּבִתְמָרִין", "עַד", "הַחֲנוּכָּה."]

inductive Produce where | wine | oil | figs deriving DecidableEq
def limitDay : Produce → Nat
  | .figs => 0
  | .wine => 1
  | .oil => 2
abbrev beforeLimit (p : Produce) (stage : Nat) := stage < limitDay p

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-shimon-b-yehotsadak» then decide ((words.drop 13).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹצָדָק"]) else
  false

theorem textualCase (p : Produce) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-yehotsadak» = true ∧
     (words.drop 17).take 9 = ["בְּיַיִן", "עַד", "הַפֶּסַח", "בְּשֶׁמֶן", "עַד", "הָעֲצֶרֶת", "וּבְגְּרוֹגְרוֹת", "עַד", "הַפּוּרִים."]) ∧
    (beforeLimit p 1 ↔ p = .oil) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-yehotsadak» = true ∧
     (words.drop 17).take 6 = ["בְּיַיִן", "עַד", "הַפֶּסַח", "בְּשֶׁמֶן", "עַד", "הָעֲצֶרֶת"]) ∧
    ((beforeLimit .oil s ∧ ¬ beforeLimit .wine s) ↔ s = 1) := by
  refine ⟨by decide, ?_⟩
  simp only [beforeLimit, limitDay]
  omega

end Talmud.WineOilAndDriedFigs
