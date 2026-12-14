import VerifiedTalmud.Catalog
/-! 2:3:3. Entry 1 is the first, entry 2 the last. The colleagues say the last; Rebbi Yose says the first. The first flag says he was told to enter, the second that the entry is the first. One cannot be liable for an entry he was told to make, so liability falls on the first. Rebbi Yose of this Amoraic discussion is identified with Rabbi Yose bar Zevida by the project’s assumed convention. -/
namespace Talmud.LiableForTheFirstOrTheLast
open Catalog

def words : List String := ["תַּמַּן", "תַּנִּינָן.", "הוֹצִיאוּ", "לוֹ", "אֶת", "הַכַּף", "וְאֶת", "הַמַּחְתָּה.", "עַל", "אֵי", "זוֹ", "מִתְחַיֵיב.", "עַל", "הָרִאשׁוֹנָה", "אוֹ", "עַל", "הָאַחֲרוֹנָה.", "חֲבֵרַיָיא", "אָמְרֵי.", "עַל", "הָאַחֳרוֹנָה.", "אֲמַר", "לוֹן", "רִבִּי", "יוֹסֵי", "אוֹמֵר.", "אוֹמְרִים", "לוֹ.", "הִיכָּנֵס.", "וְתֵימַר.", "עַל", "הָאַחֲרוֹנָה.", "אֶלָּא", "כִי", "נָן", "קַיָימִין", "עַל", "הָרִאשׁוּנָה."]

abbrev liableFor (colleaguesView : Bool) : Nat := if colleaguesView then 2 else 1
abbrev liableEntry (toldToEnter isFirst : Bool) := isFirst || !toldToEnter

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 21).take 4 = ["אֲמַר", "לוֹן", "רִבִּי", "יוֹסֵי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 17).take 3 = ["חֲבֵרַיָיא", "אָמְרֵי.", "עַל"]) ∧
    (liableFor true = 2 ∧ liableFor false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 26).take 4 = ["אוֹמְרִים", "לוֹ.", "הִיכָּנֵס.", "וְתֵימַר."]) ∧
    (liableEntry true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.LiableForTheFirstOrTheLast
