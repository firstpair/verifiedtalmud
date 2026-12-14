import VerifiedTalmud.Catalog
/-! 4:5:3. The first flag marks prayer facing east, the second standing with one’s back to the Temple. One is not turned back in any direction except the east. The flags are as above. He cites Ezekiel 8:16, where men stood with their backs to the Temple and bowed eastward to the sun. Rebbi Yose bar Abun is taken to be Rebbi Yose ben Rebbi Bun (rebbi-yose-b-rebbu-abun). -/
namespace Talmud.NoStoppingExceptEastward
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "תְּנָיי", "תַּמָּן", "לְכָל", "הָרוּחוֹת", "אֵין", "מַחְזִירִין", "חוּץ", "מֵרוּחַ", "מִזְרָחִית.", "אֲמַר", "רִבִּי", "יוֹסֵי", "בַּר", "אָבוּן", "בַּתְּחִילָּה", "אֲחוֹרֵיהֶם", "אֶל", "הֵיכַל", "יי", "וּפְנֵיהֶם", "קֵדְמָה", "וְהֵמָּה", "מִשְׁתַּחֲוִיתֶם", "קֵדְמָה", "לַשֶּׁמֶשׁ."]

abbrev permitted (facingEast backToTemple : Bool) := !facingEast && !backToTemple

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 0).take 5 = ["אָמַר", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא"]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 14).take 5 = ["אֲמַר", "רִבִּי", "יוֹסֵי", "בַּר", "אָבוּן"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 7).take 7 = ["לְכָל", "הָרוּחוֹת", "אֵין", "מַחְזִירִין", "חוּץ", "מֵרוּחַ", "מִזְרָחִית."]) ∧
    (permitted false false = true ∧ permitted true b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 20).take 3 = ["אֲחוֹרֵיהֶם", "אֶל", "הֵיכַל"]) ∧
    (permitted e true = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.NoStoppingExceptEastward
