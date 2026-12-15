import VerifiedTalmud.Catalog
/-! 9:12:1–2. Read Abba’s citation about the elders at the gate alongside the mishna. Use the catalog’s Abba son of Jeremiah entry for the patronymic with Rav. Test the converse logically without asserting that the hypothetical occurred. -/
namespace Talmud.TheGateAndTheWeddingFeast
open Catalog

def paragraph1 : List String := ["משנה:", "מִשֶּׁבָּטְלָה", "סַנְהֶדְרִין", "בָּטַל", "הַשִּׁיר", "מִבֵּית", "הַמִּשְׁתָּאוֹת", "שֶׁנֶּאֱמַר", "בַּשִּׁיר", "לֹא", "יִשְׁתּוּ", "יָיִן."]
def paragraph2 : List String := ["הלכה:", "אָבָּא", "בַּר", "רַב", "יִרְמְיָה", "אָמַר.", "זְקֵינִים", "מִשַּׁעַר", "שָׁבָתוּ", "וגו׳."]

def words : List String := paragraph1 ++ paragraph2
abbrev feastImplication (courtGone songGone : Bool) : Prop := courtGone = true → songGone = true

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-jeremiah» then decide ((words.drop 13).take 4 = ["אָבָּא", "בַּר", "רַב", "יִרְמְיָה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rebbi-abba-b-jeremiah» = true ∧
     (words.drop 1).take 6 = ["מִשֶּׁבָּטְלָה", "סַנְהֶדְרִין", "בָּטַל", "הַשִּׁיר", "מִבֵּית", "הַמִּשְׁתָּאוֹת"] ∧
     (words.drop 13).take 9 = ["אָבָּא", "בַּר", "רַב", "יִרְמְיָה", "אָמַר.", "זְקֵינִים", "מִשַּׁעַר", "שָׁבָתוּ", "וגו׳."]) ∧
    (feastImplication true s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rebbi-abba-b-jeremiah» = true ∧
     (words.drop 3).take 9 = ["בָּטַל", "הַשִּׁיר", "מִבֵּית", "הַמִּשְׁתָּאוֹת", "שֶׁנֶּאֱמַר", "בַּשִּׁיר", "לֹא", "יִשְׁתּוּ", "יָיִן."]) ∧
    (feastImplication false true ∧ ¬ (true = true → false = true)) := by
  refine ⟨by decide, ?_⟩
  simp [feastImplication]

end Talmud.TheGateAndTheWeddingFeast
