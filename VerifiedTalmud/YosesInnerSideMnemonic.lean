import VerifiedTalmud.Catalog
/-! 5:6:3. Use the bracketed Hebrew correction in Yose’s mnemonic. The inward case specifies the point of taking. Proximity to the inside remains the marker. The outward case applies it to giving, reversing which action is specified. -/
namespace Talmud.YosesInnerSideMnemonic
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹסֵה.", "זֶה", "סִימָן.", "כָּל", "הַנִּיטָּל", "(מִבִּפְנִים)", "[מִבַּחוּץ]", "לְהִינָּתֵן", "(בַּחוּץ", "נִיתָּן)", "[בִּפְנִים", "נִיטָּל]", "מִן", "הַסָּמוּךְ", "לִפְנִים.", "וְכָל", "הַיּוֹצֵא", "מִבִּפְנִים", "לְהִינָּתֵן", "בַּחוּץ", "נִיתָּן", "מִן", "הַסָּמוּךְ", "לִפְנִים."]

inductive Act where | taking | giving deriving DecidableEq
abbrev nearInside (inward : Bool) := if inward then Act.taking else Act.giving

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 1).take 2 = ["רִבִּי", "יוֹסֵה."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 5).take 2 = ["כָּל", "הַנִּיטָּל"] ∧
     (words.drop 8).take 1 = ["[מִבַּחוּץ]"] ∧
     (words.drop 12).take 5 = ["[בִּפְנִים", "נִיטָּל]", "מִן", "הַסָּמוּךְ", "לִפְנִים."]) ∧
    (nearInside true = .taking) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 17).take 9 = ["וְכָל", "הַיּוֹצֵא", "מִבִּפְנִים", "לְהִינָּתֵן", "בַּחוּץ", "נִיתָּן", "מִן", "הַסָּמוּךְ", "לִפְנִים."]) ∧
    (nearInside false = .giving ∧ nearInside d ≠ nearInside (!d)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.YosesInnerSideMnemonic
