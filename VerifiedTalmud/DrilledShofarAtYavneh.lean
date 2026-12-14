import VerifiedTalmud.Catalog
/-! 3:6:3. The first flag records that one blows such a shofar at Yavneh, the second that one blows it at Eintab (the bracketed variant, where Rav answers Rebbi Abba). Rebbi points to the practice at Yavneh, so a drilled shofar is fit. Abba bar Abba is identified with Shmuel’s father, whose catalog entry lists that name. Either reported practice suffices; only if neither place blew such a shofar would the answer fail. -/
namespace Talmud.DrilledShofarAtYavneh
open Catalog

def words : List String := ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "אָמַר.", "אַבָּא", "בַּר", "בָּא", "שָׁאַל", "לְרִבִּי.", "שׁוֹפָר", "קָדוּחַ", "מַהוּ.", "אָמַר", "לֵיהּ.", "כָּזֶה", "[תוֹקְעִין", "בְּיַבְנֶה.", "רִבִּי", "בָּא", "בָעֵי", "קוֹמֵי", "רַב.", "שׁוֹפָר", "קָדוּחַ", "מַהוּ.", "אָמַר", "לֵיהּ.", "כָּזֶה]", "תוֹקְעִין", "בְּעֵיינִי", "טָב."]

abbrev drilledPermitted (yavnehPractice eintabPractice : Bool) : Bool := yavnehPractice || eintabPractice

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 0).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא"]) else
  if p = «avuha-di-shmuel» then decide ((words.drop 5).take 3 = ["אַבָּא", "בַּר", "בָּא"]) else
  if p = «rabi» then decide ((words.drop 9).take 1 = ["לְרִבִּי."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «avuha-di-shmuel» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 10).take 3 = ["שׁוֹפָר", "קָדוּחַ", "מַהוּ."]) ∧
    (drilledPermitted true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «avuha-di-shmuel» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 15).take 3 = ["כָּזֶה", "[תוֹקְעִין", "בְּיַבְנֶה."]) ∧
    (drilledPermitted a b = false ↔ (a = false ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.DrilledShofarAtYavneh
