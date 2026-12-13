import VerifiedTalmud.Catalog
/-! 6:3:2. Model thirteen complete years preceding the reply as consecutive year labels starting at s. A label belongs to the list exactly from s up to but excluding s plus thirteen. This does not supply an absolute date. Ending a thirteen-label count with the reply instead of immediately before it moves the start forward by exactly one year. Both computations assume the same reply year. -/
namespace Talmud.AkivaAndTheFirstRecordedReply
open Catalog

def words : List String := ["הלכה:", "שְׁלשׁ", "עֶשְׂרֶה", "שָׁנָה", "עָשָׂה", "רִבִּי", "עֲקִיבָה", "נִכְנַס", "אֶצֶל", "רִבִּי", "לִיעֶזֶר", "וְלֹא", "הָיָה", "יוֹדֵעַ", "בוֹ.", "וְזוֹ", "הִיא", "תְּחִילַּת", "תְשׁוּבָתוֹ", "הָרִאשׁוֹנָה", "לִפְנֵי", "רִבִּי", "לִיעֶזֶר.", "אָמַר", "לוֹ", "רִבִּי", "יְהוֹשֻׁעַ.", "הֲלֹא", "זֶה", "הָעָם", "אֲשֶׁר", "מָאַסְתָּ", "בּוֹ", "צֵא", "נָא", "עַתָּה", "וְהִלָּחֶם", "בּוֹ."]

def attendance (start : Nat) := (List.range 13).map fun n => start+n

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 5).take 2 = ["רִבִּי", "עֲקִיבָה"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 9).take 2 = ["רִבִּי", "לִיעֶזֶר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 25).take 2 = ["רִבִּי", "יְהוֹשֻׁעַ."]) else
  false

theorem textualCase (s x : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 1).take 10 = ["שְׁלשׁ", "עֶשְׂרֶה", "שָׁנָה", "עָשָׂה", "רִבִּי", "עֲקִיבָה", "נִכְנַס", "אֶצֶל", "רִבִּי", "לִיעֶזֶר"] ∧
     (words.drop 17).take 3 = ["תְּחִילַּת", "תְשׁוּבָתוֹ", "הָרִאשׁוֹנָה"]) ∧
    (x ∈ attendance s ↔ s ≤ x ∧ x < s+13) := by
  refine ⟨by decide, ?_⟩
  simp only [attendance,List.mem_map,List.mem_range]; constructor
  · rintro ⟨i,h,rfl⟩; omega
  · intro h; exact ⟨x-s,by omega,by omega⟩

theorem consequence (s r t : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 1).take 3 = ["שְׁלשׁ", "עֶשְׂרֶה", "שָׁנָה"] ∧
     (words.drop 11).take 4 = ["וְלֹא", "הָיָה", "יוֹדֵעַ", "בוֹ."]) ∧
    (s+13 = r → t+12 = r → t = s+1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AkivaAndTheFirstRecordedReply
