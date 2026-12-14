import VerifiedTalmud.Catalog
/-! 1:5:7. The flags mark the Sabbath and the priestly watch that leaves on it. Count brotherhood, love, peace and friendship. -/
namespace Talmud.BlessingForTheDepartingWatch
open Catalog

def words : List String := ["וּבְשַׁבָּת", "מוֹסִיפִין", "בְּרָכָה", "אַחַת", "לְמִשְׁמָר", "הַיּוֹצֵא.", "מַהוּ", "בְרָכָה.", "אָמַר", "רִבִּי", "חֶלְבּוֹ", "זוּ", "הִיא", "הַשּׁוֹכֵן", "בַּבַּיִת", "הַזֶּה", "יִטַּע", "בֵּינֵיכֶם", "אַחֲוָה", "וְאַהֲבָה", "שָׁלוֹם", "וְרֵיעוּת."]

abbrev extraBlessing (sabbath watchDeparting : Bool) := sabbath && watchDeparting

def inPassage (p : Person) : Bool :=
  if p = «rabbi-helbo» then decide ((words.drop 8).take 3 = ["אָמַר", "רִבִּי", "חֶלְבּוֹ"]) else
  false

theorem textualCase (s w : Bool) :
    (inPassage «rabbi-helbo» = true ∧
     (words.drop 0).take 6 = ["וּבְשַׁבָּת", "מוֹסִיפִין", "בְּרָכָה", "אַחַת", "לְמִשְׁמָר", "הַיּוֹצֵא."]) ∧
    (extraBlessing s w = true ↔ s = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases w <;> decide

theorem consequence (b l p f : Nat) :
    (inPassage «rabbi-helbo» = true ∧
     (words.drop 16).take 6 = ["יִטַּע", "בֵּינֵיכֶם", "אַחֲוָה", "וְאַהֲבָה", "שָׁלוֹם", "וְרֵיעוּת."]) ∧
    (b = 1 → l = 1 → p = 1 → f = 1 → b + l + p + f = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BlessingForTheDepartingWatch
