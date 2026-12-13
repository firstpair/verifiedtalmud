import VerifiedTalmud.Catalog
/-! 3:8:3. TEXT Yohanan in the name of Meir contrasts the schools on a father’s declaration. -/
namespace Talmud.PaternalNazir
open Catalog

def words : List String := ["הָאִישׁ", "מַדִּיר", "וְהָאִישׁ", "מְגַלֵּחַ.", "רִבִּי", "יוֹחָנָן", "בְּשֵׁם", "רִבִּי", "מֵאִיר.", "עֶשְׂרִים", "וְאַרְבָּעָה", "דְּבָרִים", "מְקוּלֵּי", "בֵית", "שַׁמַּי", "וּמְחוּמְרֵי", "בֵית", "הִלֵּל", "וְזֶה", "אֶחָד", "מֶהֶם.", "בֵּית", "שַׁמַּי", "אוֹמְרִים.", "אֵין", "הָאִישׁ", "מַדִּיר", "אֶת", "בְּנוֹ", "בְּנָזִיר.", "וּבֵית", "הִלֵּל", "אוֹמְרִים.", "הָאִישׁ", "מַדִּיר", "אֶת", "בְּנוֹ", "בְּנָזִיר."]

def tradition (p q : Person) := p = «rabbi-yochanan-b-napacha» ∧ q = «rabbi-meir» ∧ words[5]? = some "יוֹחָנָן" ∧ words[8]? = some "מֵאִיר."

theorem shared : tradition «rabbi-yochanan-b-napacha» «rabbi-meir» ∧ (words.drop 25).take 5 = words.drop 33 ∧
    (words.drop 33).length = 5 := by unfold tradition; decide

theorem polarity : tradition «rabbi-yochanan-b-napacha» «rabbi-meir» ∧ (words.drop 24).take 6 = "אֵין" :: words.drop 33 ∧
    words[22]? ≠ words[31]? := by unfold tradition; decide

end Talmud.PaternalNazir
