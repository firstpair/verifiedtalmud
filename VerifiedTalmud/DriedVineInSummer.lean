import VerifiedTalmud.Catalog
/-! 7:2:2–3. The record gives the author he names for the clause. In winter every vine is bare. In summer the answer depends on whether vines in that place shed their leaves. -/
namespace Talmud.DriedVineInSummer
open Catalog

def paragraph2 : List String := ["הלכה:", "אָמַר", "רִבִּי", "לָעְזָר", "הֲלָכָה", "דְּרִבִּי", "מֵאִיר", "הִיא."]
def paragraph3 : List String := ["נִיחָא", "בְסִיתְוָוא", "אֲבָל", "בְקַיְיטָא.", "אִית", "אֲתָרִין", "דְּמַתְּרָן", "טַרְפֵיהֹן", "אֲפִילוּ", "בְקַיְיטָא."]

def words : List String := paragraph2 ++ paragraph3
abbrev clauseAuthor (p : Person) : Option Person := if p = «rabbi-elazar-b-pedat» then some «rabbi-meir» else none
abbrev looksLikeLiveVine (winter leavesFallInSummerThere : Bool) := winter || leavesFallInSummerThere

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 2).take 2 = ["רִבִּי", "לָעְזָר"]) else
  if p = «rabbi-meir» then decide ((words.drop 5).take 2 = ["דְּרִבִּי", "מֵאִיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 4).take 3 = ["הֲלָכָה", "דְּרִבִּי", "מֵאִיר"]) ∧
    (clauseAuthor «rabbi-elazar-b-pedat» = some «rabbi-meir») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 12).take 5 = ["אִית", "אֲתָרִין", "דְּמַתְּרָן", "טַרְפֵיהֹן", "אֲפִילוּ"]) ∧
    (looksLikeLiveVine true p = true ∧ (looksLikeLiveVine false p = true ↔ p = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.DriedVineInSummer
