import VerifiedTalmud.Catalog
/-! 2:1:5. Wherever the Mishna states “in truth”, the rule is a practice from Moses at Sinai; the flags mark the word and its occurrence in the Mishna. Rebbi La‘zar is taken as Rabbi Elazar ben Pedat. A halakha given to Moses at Sinai; the word alone outside the Mishna is not covered. -/
namespace Talmud.InTruthIsFromSinai
open Catalog

def words : List String := ["בֶּאֱֱמֶת", "אָמַר", "רִבִּי", "לָעְזָר", "כָּל", "מָקוֹם", "שֶׁשָּׁנִינוּ", "בֶּאֱמֶת", "הֲלָכָה", "לְמֹשֶׁה", "מִסִּינַי."]

abbrev fromSinai (inTruth mishnaWording : Bool) : Bool := inTruth && mishnaWording

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 3 = ["אָמַר", "רִבִּי", "לָעְזָר"]) else
  if p = «moses» then decide ((words.drop 9).take 1 = ["לְמֹשֶׁה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «moses» = true ∧
     (words.drop 4).take 4 = ["כָּל", "מָקוֹם", "שֶׁשָּׁנִינוּ", "בֶּאֱמֶת"]) ∧
    (fromSinai true true = true ∧ fromSinai false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «moses» = true ∧
     (words.drop 8).take 3 = ["הֲלָכָה", "לְמֹשֶׁה", "מִסִּינַי."]) ∧
    (fromSinai t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.InTruthIsFromSinai
