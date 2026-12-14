import VerifiedTalmud.Catalog
/-! 3:12:4. The flags record authenticating the witnesses’ handwriting and the judges’ handwriting. Count one handwriting and one judge. -/
namespace Talmud.JudgesCertificationProof
open Catalog

def words : List String := ["אִשֻּׁר", "הַדַּיָינִין", "מָהוּ", "שֶׁיְּהֵא", "צָרִיךְ", "בֵּית", "דִּין.", "רִבִּי", "הוֹשַׁעְיָה", "בְשֵׁם", "שְׁמוּאֵל", "רַב", "בַּנַּיי", "בְשֵׁם", "שְׁמוּאֵל.", "חַד", "אָמַר.", "יִתְקַיֵים", "אוֹ", "בִכְתַב", "יְדֵי", "עֵדִים", "אוֹ", "בִכְתַב", "יְדֵי", "הַדַּיָינִים.", "וְחַד", "אָמַר.", "אֲפִילוּ", "בִכְתַב", "אֶחָד", "וּבְדַיָין", "אֶחָד."]

abbrev confirmed (witnessHands judgeHands : Bool) := witnessHands || judgeHands

def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 8).take 1 = ["הוֹשַׁעְיָה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 10).take 1 = ["שְׁמוּאֵל"]) else
  false

theorem textualCase (w j : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 17).take 9 = ["יִתְקַיֵים", "אוֹ", "בִכְתַב", "יְדֵי", "עֵדִים", "אוֹ", "בִכְתַב", "יְדֵי", "הַדַּיָינִים."]) ∧
    (confirmed w j = false ↔ w = false ∧ j = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases j <;> decide

theorem consequence (h j : Nat) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 28).take 5 = ["אֲפִילוּ", "בִכְתַב", "אֶחָד", "וּבְדַיָין", "אֶחָד."]) ∧
    (h = 1 → j = 1 → h + j = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.JudgesCertificationProof
