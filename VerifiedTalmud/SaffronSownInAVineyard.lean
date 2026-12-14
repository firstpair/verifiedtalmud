import VerifiedTalmud.Catalog
/-! 9:7:4. The first flag marks saffron, the second that it is sown in a vineyard. Sowing saffron in a vineyard was the offence. Ulla is left unnamed: the Jerusalem Talmud name may be Ulla bar Yishmael rather than the Babylonian Ulla. Rebbi Yose ben Rebbi Bun (rebbi-yose-b-rebbu-abun, whose aliases include רבי יוסי בירבי בון) reports it (1). -/
namespace Talmud.SaffronSownInAVineyard
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "עִולָא", "הָיָה", "רוֹצֶה", "לְקַלְּלָן", "שֶּׁהֵן", "זוֹרְעִין", "כּוּרְכְּמִין", "בַּכֶּרֶם."]

abbrev mixedSowing (saffron inVineyard : Bool) : Bool := saffron && inVineyard
abbrev reporter (p : Person) : Nat := if p = «rebbi-yose-b-rebbu-abun» then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 0).take 5 = ["אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן."]) else
  false

theorem textualCase (s v : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 9).take 4 = ["שֶּׁהֵן", "זוֹרְעִין", "כּוּרְכְּמִין", "בַּכֶּרֶם."]) ∧
    (mixedSowing s v = true ↔ (s = true ∧ v = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases v <;> decide

theorem consequence  :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 5).take 4 = ["עִולָא", "הָיָה", "רוֹצֶה", "לְקַלְּלָן"]) ∧
    (reporter «rebbi-yose-b-rebbu-abun» = 1 ∧ mixedSowing true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SaffronSownInAVineyard
