import VerifiedTalmud.Catalog
/-! 5b:7. Read the text as two groups of three letters. Count the three seated participants in each following exchange in the order given, without guessing a one-to-one decoding of the second group. Restrict the lists to those introduced as sitting together. Rav Naḥman and Rav Sheshet recur in order, with Rav Huna in the first group and Rav Adda bar Mattana in the second. -/
namespace Talmud.TwoGroupsInTheMnemonic
open Catalog

def words : List String := ["(סימן", "הנ\"ש", "בש\"ר)"]
def context5bp8 : List String := ["יתיב", "רב", "הונא", "ורב", "נחמן", "ויתיב", "רב", "ששת", "גבייהו", "ויתבי", "וקאמרי", "קשיא", "ליה", "לריש", "לקיש", "אשם", "דלא", "אתי", "לאחר", "מיתה", "לימא", "ליה", "ר\"א", "אשם", "נמי", "אתי", "לאחר", "מיתה"]
def context5bp15 : List String := ["יתבי", "רב", "נחמן", "ורב", "ששת", "ויתיב", "רב", "אדא", "בר", "מתנה", "גבייהו", "ויתבי", "וקאמרי", "הא", "דקאמר", "רבי", "אלעזר", "מצינו", "בבאין", "לאחר", "מיתה", "שהן", "כשרין", "ואין", "מרצין", "לימא", "ליה", "ריש", "לקיש", "הנהו", "נמי", "לייתו", "ולירצו"]


def groupOne : List Person := [«rav-huna», «rav-nachman-b-yaakov», «rav-sheshet»]
def groupTwo : List Person := [«rav-nachman-b-yaakov», «rav-sheshet», «rav-adda-b-matna»]
def shared := groupOne.filter (fun p => groupTwo.contains p)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((context5bp8.drop 1).take 2 = ["רב", "הונא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((context5bp8.drop 3).take 2 = ["ורב", "נחמן"]) else
  if p = «rav-sheshet» then decide ((context5bp8.drop 6).take 2 = ["רב", "ששת"]) else
  if p = «rav-adda-b-matna» then decide ((context5bp15.drop 6).take 4 = ["רב", "אדא", "בר", "מתנה"]) else
  false

theorem twoTriples :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rav-adda-b-matna» = true ∧
     (context5bp15.drop 1).take 4 = ["רב", "נחמן", "ורב", "ששת"] ∧
     (words.drop 0).take 3 = ["(סימן", "הנ\"ש", "בש\"ר)"]) ∧
    (groupOne.length = "הנש".length ∧ groupTwo.length = "בשר".length ∧ groupOne ≠ groupTwo) := by
  refine ⟨by decide, ?_⟩
  decide

theorem returningParticipants :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rav-adda-b-matna» = true ∧
     (context5bp15.drop 1).take 4 = ["רב", "נחמן", "ורב", "ששת"] ∧
     (words.drop 1).take 2 = ["הנ\"ש", "בש\"ר)"]) ∧
    (shared = [«rav-nachman-b-yaakov», «rav-sheshet»] ∧ groupOne.drop 1 = groupTwo.take 2 ∧ «rav-huna» ∉ groupTwo ∧ «rav-adda-b-matna» ∉ groupOne) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoGroupsInTheMnemonic
