import VerifiedTalmud.Catalog
/-! 3:6:6. The question about Solomon’s vessels arises on the first-use reading when vessels already consecrated like those of Moses are unavailable. Under the first-use reading the two transitions have the same result precisely when the availability of earlier vessels is the same. -/
namespace Talmud.SuccessiveTempleVessels
open Catalog

def words : List String := ["כְּלֵי", "שָׁרֵת", "מֵאֵימָתַי", "הֵן", "קְדֵישִׁין.", "מִיַּד", "אוֹ", "בִשְׁעַת", "הַתַּשְׁמִישׁ.", "אִין", "תֵּימַר.", "מִיַּד.", "נִיחָא.", "אִין", "תֵּימַר.", "בִּשְׁעַת", "הַתַּשְׁמִישׁ.", "כְּאַחַת", "הֵן", "קְדוֹשִׁין.", "נִיחָא", "שֶׁלְמֹשֶׁה", "שֶׁנִּתְקַדְּשׁוּ", "בְשֶׁמֶן", "הַמִּשְׁחָה.", "בְּרַם", "שֶׁלִּשְׁלֹמֹה", "כְּאַחַת", "הֵן", "קְדֵישִׁין", "וּמִתְקַדְּשִׁין.", "בִּכְנִיסָתָן", "לָאָרֶץ", "הָיוּ", "מְפַנִּין", "מִתּוֹךְ", "שֶׁל", "מֹשֶׁה", "לְתוֹךְ", "שֶׁלִּשְׁלֹמֹה.", "לֹא", "הָיָה", "שָׁם", "שֶׁלְמֹשֶׁה", "כְּאַחַת", "הֵן", "קְדֵישִׁין", "וּמִתְקַדְּשִׁין.", "וּבָעֲלִיָיתָן", "מִן", "הַגּוֹלָה", "הָיוּ", "מְפַנִּין", "מִתּוֹךְ", "שֶׁלִּשְׁלֹמֹה", "לְתוֹךְ", "שֶׁלָּהֶם.", "לֹא", "הָיָה", "שָׁם", "שֶׁלִּשְׁלֹמֹה", "כְּאַחַת", "הֵן", "קְדֵישִׁין", "וּמִתְקַדְּשִׁין."]

def simultaneous (immediate earlierAvailable : Bool) := !immediate && !earlierAvailable

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 21).take 1 = ["שֶׁלְמֹשֶׁה"]) else
  if p = «king-solomon» then decide ((words.drop 26).take 1 = ["שֶׁלִּשְׁלֹמֹה"]) else
  false

theorem textualCase (i m : Bool) :
    (inPassage «moses» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 5).take 4 = ["מִיַּד", "אוֹ", "בִשְׁעַת", "הַתַּשְׁמִישׁ."] ∧
     (words.drop 20).take 5 = ["נִיחָא", "שֶׁלְמֹשֶׁה", "שֶׁנִּתְקַדְּשׁוּ", "בְשֶׁמֶן", "הַמִּשְׁחָה."] ∧
     (words.drop 25).take 6 = ["בְּרַם", "שֶׁלִּשְׁלֹמֹה", "כְּאַחַת", "הֵן", "קְדֵישִׁין", "וּמִתְקַדְּשִׁין."]) ∧
    (simultaneous i m = true ↔ i = false ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases m <;> decide

theorem consequence (m s : Bool) :
    (inPassage «moses» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 40).take 8 = ["לֹא", "הָיָה", "שָׁם", "שֶׁלְמֹשֶׁה", "כְּאַחַת", "הֵן", "קְדֵישִׁין", "וּמִתְקַדְּשִׁין."] ∧
     (words.drop 57).take 8 = ["לֹא", "הָיָה", "שָׁם", "שֶׁלִּשְׁלֹמֹה", "כְּאַחַת", "הֵן", "קְדֵישִׁין", "וּמִתְקַדְּשִׁין."]) ∧
    (simultaneous false m = simultaneous false s ↔ m = s) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> decide

end Talmud.SuccessiveTempleVessels
