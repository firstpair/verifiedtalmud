import VerifiedTalmud.Catalog
/-! 8:4:9–10. The colleagues distinguish the barrels by order and Rabbi Yose by contents. Each reading names two. Each line rejects a case as unreasonable. A true flag marks a case to which that objection applies. -/
namespace Talmud.TwoBarrelsReadings
open Catalog

def paragraph9 : List String := ["עַל", "דַּעְתֵּיהוֹן", "דַחֲבֵרַיָיא", "חָבִית", "הָרִאשׁוֹנָה", "וְחָבִית", "הַשְּׁנִיָּיה.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוֹסֵי", "חָבִית", "שֶׁל", "יַיִן", "וְחָבִית", "שֶׁל", "שֶׁמֶן."]
def paragraph10 : List String := ["לֹא", "מִסְתַּבְּרָא", "אִם", "הָיְתָה", "כְּבָר", "טְמֵאָה.", "לֹא", "מִסְתַּבְּרָא", "אִם", "הָיְתָה", "שִׁפְחָה", "אַחַת."]

def words : List String := paragraph9 ++ paragraph10
abbrev plausible (objection : Bool) := !objection

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 10).take 1 = ["יוֹסֵי"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 3).take 4 = ["חָבִית", "הָרִאשׁוֹנָה", "וְחָבִית", "הַשְּׁנִיָּיה."] ∧
     (words.drop 11).take 6 = ["חָבִית", "שֶׁל", "יַיִן", "וְחָבִית", "שֶׁל", "שֶׁמֶן."]) ∧
    (a = 1 + 1 → b = 1 + 1 → a = b ∧ a = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (o : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 17).take 6 = ["לֹא", "מִסְתַּבְּרָא", "אִם", "הָיְתָה", "כְּבָר", "טְמֵאָה."] ∧
     (words.drop 23).take 6 = ["לֹא", "מִסְתַּבְּרָא", "אִם", "הָיְתָה", "שִׁפְחָה", "אַחַת."]) ∧
    (plausible o = false ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.TwoBarrelsReadings
