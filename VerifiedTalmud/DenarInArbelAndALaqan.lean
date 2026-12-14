import VerifiedTalmud.Catalog
/-! 4:1:5. A denar is worth 2000 here and 2000 and a laqan in Arbel; the laqan is left as a variable of at least one unit. He takes 2000 here and gives 2000 and a laqan in Arbel; the difference per denar is the laqan. -/
namespace Talmud.DenarInArbelAndALaqan
open Catalog

def words : List String := ["תַּנֵּי", "מִשְׂתַּכֵּר", "הוּא", "אָדָם", "עַד", "שֶׁקֶל.", "מִשְֹתַּכֵּר", "הוּא", "אָדָם", "עַד", "רְבִיעִית.", "הֵיךְ", "עֲבִדָא", "דִּינָרָא", "הָכָא", "בִתְרֵין", "אֲלָפִין", "וּבְאַרְבְּאֵל", "בִּתְרֵין", "אֲלָפִין", "וְלֶקָּן", "וְהוּא", "בָּעֵי", "מִיתֵּן", "חֲמִשִּׁים", "רִיבּוֹא", "וּמֵיסוּק.", "דִיהַב", "לֵיהּ", "הָכָא", "בִּתְרֵין", "אֲלָפִין", "וּבְאַרְבֵּלִין", "בִּתְרֵין", "וְלַקָּן."]

abbrev arbelPrice (base laqan : Nat) := base + laqan

theorem textualCase (b l : Nat) :
    ((words.drop 13).take 8 = ["דִּינָרָא", "הָכָא", "בִתְרֵין", "אֲלָפִין", "וּבְאַרְבְּאֵל", "בִּתְרֵין", "אֲלָפִין", "וְלֶקָּן"]) ∧
    (b = 2000 → l ≥ 1 → arbelPrice b l > b) := by
  refine ⟨by decide, ?_⟩
  unfold arbelPrice
  omega

theorem consequence (h a l : Nat) :
    ((words.drop 27).take 8 = ["דִיהַב", "לֵיהּ", "הָכָא", "בִּתְרֵין", "אֲלָפִין", "וּבְאַרְבֵּלִין", "בִּתְרֵין", "וְלַקָּן."]) ∧
    (h = 2000 → a = 2000 → arbelPrice a l - h = l) := by
  refine ⟨by decide, ?_⟩
  unfold arbelPrice
  omega

end Talmud.DenarInArbelAndALaqan
