import VerifiedTalmud.Catalog
/-! 7:10:11. The flags mark burning incense to demons and inclusion of everything in one act. Each is reported in Rabbi Yasa’s name. His report gives the single-act reason. -/
namespace Talmud.TwoReasonsFromYasa
open Catalog

def words : List String := ["מִילֵּיהוֹן", "דְּרַבָּנִין", "מְסַיְיעָן", "לְרִבִּי", "יָסָא.", "דְּאָמַר", "רִבִּי", "יָסָא", "בְשֵׁם", "רַבָּנִין.", "מִפְּנֵי", "שֶׁהֵן", "מַקְטִירִין", "לַשֵּׁדִים.", "רִבִּי", "הִילָא", "בְשֵׁם", "רִבִּי", "יָסָא.", "מִפְּנֵי", "שֶׁנִּכְלְלוּ", "כוּלָּן", "עַל", "יְדֵי", "מַעֲשֶׂה."]

abbrev liable (incense oneAct : Bool) := incense || oneAct

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 4).take 1 = ["יָסָא."]) else
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 15).take 1 = ["הִילָא"]) else
  false

theorem textualCase (i o : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 10).take 4 = ["מִפְּנֵי", "שֶׁהֵן", "מַקְטִירִין", "לַשֵּׁדִים."]) ∧
    (liable i o = true ↔ i = true ∨ o = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 19).take 6 = ["מִפְּנֵי", "שֶׁנִּכְלְלוּ", "כוּלָּן", "עַל", "יְדֵי", "מַעֲשֶׂה."]) ∧
    (liable false o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.TwoReasonsFromYasa
