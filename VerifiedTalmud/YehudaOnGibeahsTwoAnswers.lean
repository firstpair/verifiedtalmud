import VerifiedTalmud.Catalog
/-! 7:3:7. Rabbi Yehuda distinguishes an instruction from an assurance. Only the first answer includes the instruction without the assurance. The two answers give the same directive. Their different assurances show why the wording of the first does not warrant reading a promise into it. -/
namespace Talmud.YehudaOnGibeahsTwoAnswers
open Catalog

def words : List String := ["וְלָמָּה", "נִקְרָא", "שְׁמָם", "אוּרִים.", "שֶׁהֵן", "מֵאִירִין", "לְיִשְׂרָאֵל.", "וְתוּמִּים.", "שֶׁהֵן", "מְתִימִין", "לִפְנֵיהֶם", "אֶת", "הַדֶּרֶךְ.", "שֶׁבְּשָׁעָה", "שֶׁהָיוּ", "יִשְׂרָאֵל", "תְּמִימִין", "הָיוּ", "מְכַוְונִין", "לָהֵן", "אֶת", "הַדֶּרֶךְ.", "שֶׁכֵּן", "מָצָאנוּ", "(שֶׁוִודוּ)", "[שֶׁבִּידּוּ]", "לָהֶן", "בְּגֶבַע", "בִּנְיָמִן.", "אָמַר", "רִבִּי", "יְהוּדָה.", "חַס", "וְשָׁלוֹם", "לֹא", "(וִודוּ)", "[בִידוּ]", "לָהֶם", "בְּגֶבַע", "בִּנְיָמִן.", "שֶׁבָּרִאשׁוֹנָה", "אָמַר", "עֲלֵה", "וְלֹא", "אָמַר", "נְתַתִּיו.", "וּבַשְּׁנִיָיה", "אָמַר", "עֲלֵה", "וְאָמַר", "נְתַתִּיו."]

def directive (_second : Bool) := true
def assurance (second : Bool) := second

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 30).take 2 = ["רִבִּי", "יְהוּדָה."]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 40).take 11 = ["שֶׁבָּרִאשׁוֹנָה", "אָמַר", "עֲלֵה", "וְלֹא", "אָמַר", "נְתַתִּיו.", "וּבַשְּׁנִיָיה", "אָמַר", "עֲלֵה", "וְאָמַר", "נְתַתִּיו."]) ∧
    ((directive s = true ∧ assurance s = false) ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 32).take 8 = ["חַס", "וְשָׁלוֹם", "לֹא", "(וִודוּ)", "[בִידוּ]", "לָהֶם", "בְּגֶבַע", "בִּנְיָמִן."] ∧
     (words.drop 40).take 6 = ["שֶׁבָּרִאשׁוֹנָה", "אָמַר", "עֲלֵה", "וְלֹא", "אָמַר", "נְתַתִּיו."]) ∧
    (directive a = directive b ∧ (assurance a = assurance b ↔ a = b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.YehudaOnGibeahsTwoAnswers
