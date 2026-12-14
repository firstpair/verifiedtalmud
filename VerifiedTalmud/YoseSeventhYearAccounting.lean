import VerifiedTalmud.Catalog
/-! 5:2:6. Fix the planting, treatment and removal dates in Rabbi Yose’s example. The two branches differ over whether the entire crop goes to the poor. Treat both readings as possible. No single yes or no verdict on the entire crop holds across them. This does not specify a fractional allocation. -/
namespace Talmud.YoseSeventhYearAccounting
open Catalog

def words : List String := ["רִבִּי", "יוֹסֵה", "פָּתַר", "לָהּ", "מַתְנִיתָא", "לִפְנֵי", "רֹאשׁ", "הַשָּׁנָה", "הַשְּׁבִיעִית.", "נְטָעוֹ", "לִפְנֵי", "רֹאשׁ", "הַשָּׁנָה", "שְׁבִיעִית", "עָשָׂה", "בֵיצִים", "לִפְנֵי", "שְׁבִיעִית", "וְדִיכְּנוֹ", "בַּשְּׁבִיעִית", "עָקְרוֹ", "בְמוֹצָאֵי", "שְׁבִיעִית.", "אִין", "תֵּימַר", "דִּיכּוּן", "כְּעִיקּוּר", "כּוּלּוֹ", "לָעֲנִיִים.", "אִין", "תֵּימַר", "אֵין", "דִּיכּוּן", "כְּעִיקֻּר", "אֵין", "כּוּלּוֹ", "לָעֲנִיִים.", "מִסָּפֵק", "יַעֲשֶׂה", "חֶשְׁבּוֹן", "עִם", "הָעֲנִיִים."]

abbrev entireCrop (treatedAsUprooted : Bool) := treatedAsUprooted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 1).take 1 = ["יוֹסֵה"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 0).take 4 = ["רִבִּי", "יוֹסֵה", "פָּתַר", "לָהּ"] ∧
     (words.drop 23).take 6 = ["אִין", "תֵּימַר", "דִּיכּוּן", "כְּעִיקּוּר", "כּוּלּוֹ", "לָעֲנִיִים."]) ∧
    (entireCrop a ≠ entireCrop b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 34).take 8 = ["אֵין", "כּוּלּוֹ", "לָעֲנִיִים.", "מִסָּפֵק", "יַעֲשֶׂה", "חֶשְׁבּוֹן", "עִם", "הָעֲנִיִים."]) ∧
    (¬ (entireCrop true = v ∧ entireCrop false = v)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.YoseSeventhYearAccounting
