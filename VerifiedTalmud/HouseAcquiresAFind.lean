import VerifiedTalmud.Catalog
/-! 1:4:3. The first flag marks the owner’s declaration and the second that the find was known to be there. The master said nothing, so his tree did not acquire the chicks and the sharecropper did not need to return them. -/
namespace Talmud.HouseAcquiresAFind
open Catalog

def words : List String := ["תַּנֵּי.", "הָאוֹמֵר.", "יִזְכֶּה", "לִי", "בֵיתִי", "בִּמְצִיאָה", "שֶׁנָּפְלָה", "לְתוֹכָהּ.", "לֹא", "אָמַר", "כְּלוּם.", "יָצָא", "שֵׁם", "לִמְצִיאָתוֹ", "דְּבָרָיו", "קַיָימִין.", "כְּהָדָא", "אָרִיסֵיהּ", "דְּרִבִּי", "בָּא", "בַּר", "מִינָא", "סְלִיק", "לְדִיקְלָא", "אַשְׁכָּח", "גּוֹזָלִין", "וְנַסְתּוֹן.", "אֲזַל", "שְׁאִל", "לְרַב.", "לֹא", "אָמַר", "לֵיהּ", "כְּלוּם.", "אֲזַל", "חֲזַר.", "אָמַר", "רִבִּי", "בָּא", "בַּר", "מִינָא.", "קַשְׁיָיא", "לֹן", "הֲוִיתָא", "חֲזָרוּתֵי", "יֹתֵר", "מִמְּצִיאָתוֹ."]

abbrev houseAcquires (declared known : Bool) := declared && known
abbrev mustReturn (ownerDeclared known : Bool) := houseAcquires ownerDeclared known

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-mina» then decide ((words.drop 19).take 3 = ["בָּא", "בַּר", "מִינָא"]) else
  false

theorem textualCase (d k : Bool) :
    (inPassage «rebbi-abba-b-mina» = true ∧
     (words.drop 8).take 8 = ["לֹא", "אָמַר", "כְּלוּם.", "יָצָא", "שֵׁם", "לִמְצִיאָתוֹ", "דְּבָרָיו", "קַיָימִין."]) ∧
    (houseAcquires d k = true ↔ d = true ∧ k = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases k <;> decide

theorem consequence (k : Bool) :
    (inPassage «rebbi-abba-b-mina» = true ∧
     (words.drop 41).take 6 = ["קַשְׁיָיא", "לֹן", "הֲוִיתָא", "חֲזָרוּתֵי", "יֹתֵר", "מִמְּצִיאָתוֹ."]) ∧
    (mustReturn false k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.HouseAcquiresAFind
