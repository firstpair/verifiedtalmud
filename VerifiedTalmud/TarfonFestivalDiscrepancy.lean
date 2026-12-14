import VerifiedTalmud.Catalog
/-! 5:2:12. Treat the end of Sukkot and the following end of Passover as ordered dates. Each report of eating under Rabbi Tarfon’s direction gives an upper bound on the earliest permitted date. Compare whether the meal has happened by day d. Allow the first permitted day t to precede either reported meal. Every t compatible with the earlier observation also fits the later one. -/
namespace Talmud.TarfonFestivalDiscrepancy
open Catalog

def words : List String := ["תַּנֵּי", "אָמַר", "רִבִּי", "יוּדָה", "מַעֲשֶׂה", "שֶׁהָיִינוּ", "בְעֵין", "כּוּשִׁין", "וְאָכַלְנוּ", "לוּף", "עַל", "פִּי", "רִבִּי", "טַרְפוֹן", "בְּמוֹצָאֵי", "הַחַג", "שֶׁל", "מוֹצָאֵי", "שְׁבִיעִית.", "אָמַר", "לוֹ", "רִבִּי", "יוֹסֵה", "עִמָּךְ", "הָיִיתִי", "וְלֹא", "הָיָה", "אֶלָּא", "מוֹצָאֵי", "הַפֶּסַח."]

def inferEarliestBound (speaker : Person) (festival passover : Nat) := if speaker = «rabbi-yehudah-b-ilai» then festival else passover

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 1 = ["יוּדָה"]) else
  if p = «rabbi-tarfon» then decide ((words.drop 13).take 1 = ["טַרְפוֹן"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 22).take 1 = ["יוֹסֵה"]) else
  false

theorem textualCase (festival passover d : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 14).take 5 = ["בְּמוֹצָאֵי", "הַחַג", "שֶׁל", "מוֹצָאֵי", "שְׁבִיעִית."] ∧
     (words.drop 25).take 5 = ["וְלֹא", "הָיָה", "אֶלָּא", "מוֹצָאֵי", "הַפֶּסַח."]) ∧
    (festival < passover → ((inferEarliestBound «rabbi-yehudah-b-ilai» festival passover ≤ d ∧ ¬ inferEarliestBound «rabbi-yose-b-chalafta» festival passover ≤ d) ↔ festival ≤ d ∧ d < passover)) := by
  refine ⟨by decide, ?_⟩
  intro _
  change (festival ≤ d ∧ ¬ passover ≤ d) ↔ _
  omega

theorem consequence (festival passover t : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 19).take 6 = ["אָמַר", "לוֹ", "רִבִּי", "יוֹסֵה", "עִמָּךְ", "הָיִיתִי"]) ∧
    (festival < passover → t ≤ inferEarliestBound «rabbi-yehudah-b-ilai» festival passover → t < inferEarliestBound «rabbi-yose-b-chalafta» festival passover) := by
  refine ⟨by decide, ?_⟩
  change festival < passover → t ≤ festival → t < passover
  omega

end Talmud.TarfonFestivalDiscrepancy
