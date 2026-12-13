import VerifiedTalmud.Catalog
/-! 16:3:4. For distinct times the order aligned with Rabbi Yose son of Rabbi Bon excludes exactly the order assigned to the stricter view. Neither ordering provides a classification for identical timestamps. This is the only missing case in the temporal model. -/
namespace Talmud.YoseAndTheOrderOfTheInvitation
open Catalog

def words : List String := ["תַּנֵּי.", "אֵין", "מַעֲרִימִין.", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוֹן", "אָמַר.", "מַעֲרִימִין.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "מַצִּיל", "וְאַחַר", "כָּךְ", "מְזַמֵּן.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "מְזַמֵּן", "וְאַחַר", "כָּךְ", "מַצִּיל.", "מָאן", "דָּמַר.", "מַצִּיל", "וְאַחַר", "כָּךְ", "מְזַמֵּן.", "כְּמָאן", "דָּמַר.", "מַעֲרִימִין.", "וּמָאן", "דָּמַר.", "מְזַמֵּן", "וְאַחַר", "כָּךְ", "מַצִּיל.", "כְּמָאן", "דָּמַר.", "אֵין", "מַעֲרִימִין."]

def allows (rescue invite : Nat) := rescue < invite
def forbids (rescue invite : Nat) := invite < rescue

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 3).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוֹן"]) else
  false

theorem textualCase (r i : Nat) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 25).take 7 = ["מַצִּיל", "וְאַחַר", "כָּךְ", "מְזַמֵּן.", "כְּמָאן", "דָּמַר.", "מַעֲרִימִין."] ∧
     (words.drop 34).take 8 = ["מְזַמֵּן", "וְאַחַר", "כָּךְ", "מַצִּיל.", "כְּמָאן", "דָּמַר.", "אֵין", "מַעֲרִימִין."]) ∧
    (r ≠ i → (allows r i ↔ ¬ forbids r i)) := by
  refine ⟨by decide, ?_⟩
  unfold allows forbids
  omega

theorem consequence (r i : Nat) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 9).take 14 = ["אִית", "תַּנָּיֵי", "תַנֵּי.", "מַצִּיל", "וְאַחַר", "כָּךְ", "מְזַמֵּן.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "מְזַמֵּן", "וְאַחַר", "כָּךְ", "מַצִּיל."]) ∧
    (¬ allows r i ∧ ¬ forbids r i ↔ r = i) := by
  refine ⟨by decide, ?_⟩
  unfold allows forbids
  omega

end Talmud.YoseAndTheOrderOfTheInvitation
