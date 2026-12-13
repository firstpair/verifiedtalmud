import VerifiedTalmud.Catalog
/-! 3:1:5. Rabbi Zeira’s distinction singles out contamination through food. Across these two cases, retaining impurity is exactly the alternative to that qualification. Within the stated comparison, two liquid samples that differ in the reported outcome cannot have the same source of contamination, and conversely. -/
namespace Talmud.OriginOfLiquidImpurity
open Catalog

def words : List String := ["רִבִּי", "אָחָא", "בְשֵׁם", "רִבִּי", "זְעוּרָה.", "הָדָא", "דַתְּ", "אֲמַר.", "כְּמַשְׁקִין", "שֶׁנִּיטְמוּ", "בְאוֹכְלִין.", "אֲבָל", "בְּמַשְׁקִין", "שֶׁנִּיטְמוּ", "בְשֶׁרֶץ", "טְמֵאִים", "הֵן."]

inductive Cause where | food | creepingThing deriving DecidableEq
def qualifies (c : Cause) := decide (c = .food)
def retained (c : Cause) := decide (c = .creepingThing)

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 3).take 2 = ["רִבִּי", "זְעוּרָה."]) else
  false

theorem textualCase (c : Cause) :
    (inPassage «rav-zera» = true ∧
     (words.drop 8).take 3 = ["כְּמַשְׁקִין", "שֶׁנִּיטְמוּ", "בְאוֹכְלִין."] ∧
     (words.drop 11).take 6 = ["אֲבָל", "בְּמַשְׁקִין", "שֶׁנִּיטְמוּ", "בְשֶׁרֶץ", "טְמֵאִים", "הֵן."]) ∧
    (retained c = true ↔ qualifies c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a b : Cause) :
    (inPassage «rav-zera» = true ∧
     (words.drop 8).take 3 = ["כְּמַשְׁקִין", "שֶׁנִּיטְמוּ", "בְאוֹכְלִין."] ∧
     (words.drop 11).take 6 = ["אֲבָל", "בְּמַשְׁקִין", "שֶׁנִּיטְמוּ", "בְשֶׁרֶץ", "טְמֵאִים", "הֵן."]) ∧
    (retained a ≠ retained b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.OriginOfLiquidImpurity
